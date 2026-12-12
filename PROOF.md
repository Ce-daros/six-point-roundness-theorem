# 球面六点的平均球形度上界

**定理（Protect4Conjecture）**　任取六个带标号的单位向量，允许重合。对每个四元子集，记 $D$ 为从同一顶点出发的三条棱的行列式，$N$ 为四个面的面积之和的两倍，令 $G=D^2/N^3$，当 $N=0$ 时取 $G=0$。则

$$
\frac{8\pi}{15}\sum_{|I|=4}G_I
\leq \frac{16\pi}{5(2+\sqrt3)^3}.
$$

等号成立当且仅当六点是正八面体的顶点。

这是一个计算机辅助证明。关键是下面的四点引理。全域覆盖使用 C++ 整数运算，常数和驻点使用 Python 精确有理数运算。Lean 已检查最长边坐标的完备性、区间计算的可靠性、两处局部二次型的正性以及从四点引理到定理的推导。第 7 节记录了已由内核完整重放的一个分区。全域重放和两个局部余项界仍待完成。

## 1. 从四点引理推出定理

取 $C=6/(2+\sqrt3)^3$。使用 [SOSCert6to4.lean](Protect4/SOSCert6to4.lean) 中的五组精确权重及多项式。为方便核对，记 $P=\mathrm{phi4}$。对四元组中的一条无向边 $ij$，其余两点记为 $k,l$，定义

$$
B(E,T_k,T_l)=\frac{(E+2T_k+2T_l)^2-2(T_k-T_l)^2}{3},
\qquad
P=\frac C{15}-\sum_{m=1}^5 w_m \sum_{i<j}B(E_m,T_{mk},T_{ml}).
$$

前三组 $E=0$，$T_k=g(i\cdot j,i\cdot k,j\cdot k)\det(i,j,k)$。后两组 $E=f(i\cdot j)$，$T_k=h(i\cdot j,i\cdot k,j\cdot k,\det(i,j,k)^2)$。这里用点的标号代表向量。交换边的方向或作正交变换不改变 $B$，因为奇次组中两个 $T$ 同时变号或同时不变。故 $P$ 与 $G$ 都只依赖于无标号构型。

**四点引理**　对任意四个单位向量，$G\le P$，且取等时任意两个不同标号的内积都属于 $\{0,-1\}$。

先假定此引理。对六点中的每一条固定边，把其余四个标号中选两个所对应的六项相加。展开平方得

$$
\sum_{k<l} B(E,T_k,T_l)=2\left(E+\sum_k T_k\right)^2.
$$

五个权重均严格为正，故 $\sum_I G_I\le\sum_I P_I\le C$，乘以 $8\pi/15$ 即得上界。若取等，每个 $P_I-G_I$ 都为零。每对标号同属某个四元组，因此两两内积只能为 $0$ 或 $-1$。同一直线上最多两个点，且必须互为对径点。不同直线互相垂直，至多三条。六个标号迫使三条轴都各有一对对径点。

反过来，正八面体有三个四元组为平面正方形，其余十二个都有 $D^2=4$ 和 $N=4+2\sqrt3$，故总和恰为 $C$。这部分对应 [protect4Conjecture_of_four_point](Protect4/ConjectureAssembly.lean)。

## 2. 四点构型的完整参数域

选最长边 $AB$，将其方向取为第三坐标轴。由于两端模长相同，边的中点与该轴正交。必要时交换另外两点，再选轴的正方向，使 $C_z\ge |D_z|$。旋转和反射水平平面，使 $C_y=0,\ C_x\ge0,\ D_y\ge0$。水平投影为零时可任意选择对应的方位角。若最长边为零，六条边全为零，取竖直轴垂直于公共向量即可。

设 $r=u^2+v^2$，并定义

$$
(x,y,k)=\frac{(2u,2v,1-r)}{1+r},\qquad
(b,c)=L(t),\quad(d,e)=L(s),\quad(f,g)=L(w),\qquad
L(z)=\frac{(1-z^2,2z)}{1+z^2}.
$$

取 $X=-dg,\ Y=df$。四点即

$$
A=(x,y,k),\quad B=(x,y,-k),\quad C=(b,0,c),\quad D=(X,Y,e).
$$

只需覆盖 $u,v,s,w\in[-1,1]$，$t\in[0,1]$，$r\le1$，$|s|\le t$。确实，$u=x/(1+k),v=y/(1+k)$。$L$ 覆盖右半圆，逆映射是 $(b,c)\mapsto c/(1+b)$。第二分量随参数递增，故 $|e|\le c$ 给出 $|s|\le t$。若 $d>0$，取 $w=-X/(d+Y)$，否则任选 $w$。另外，$A\cdot B$ 不大于其他五个内积。检查时可以略去已由 $kc\ge0$ 和 $B\cdot C\ge A\cdot B$ 推出的 $A\cdot C\ge A\cdot B$。

## 3. 覆盖每个闭盒的判据

[整数程序](scripts/four_point.cpp) 的 `evaluate` 直接代入上面的坐标。两倍面积和与体积项可写成

$$
\begin{aligned}
N &=2k\left(\sqrt{(b-x)^2+y^2}+\sqrt{(X-x)^2+(Y-y)^2}\right)\\
 &\quad+\|(C-A)\times(D-A)\|+\|(C-B)\times(D-B)\|,\\
D_{\rm vol}^2&=4k^2((b-x)Y+y(X-b))^2.
\end{aligned}
$$

以下用 $D_{\rm vol}$ 区分行列式和第四个点。每个盒子有下列几种处理方式。

1. 若某一条参数约束或最长边约束在盒内处处不成立，排除该盒。
2. 记 $K$ 为 $k$ 的上界，$p$ 为 $P$ 的下界。若 $0\le K,\ 2K^2\le1$ 且 $100p\sqrt{1-K^2}>K$，由 [tetScore_le_sharp_diameter_100](Protect4/LocalMinorant.lean) 代入最长边平方 $4k^2$ 得 $G\le k/(100\sqrt{1-k^2})<P$。$k=0$ 时直接用 $G=0$。程序将 $p$ 再向下截到至多 $1/10$，根号向下取整。
3. 若 $k>0$ 且 $432k^2P>N$，由同文件中的 `tetScore_le_area_div_108_edgeSq` 得 $G\le N/(432k^2)<P$。这也包括 $N=0$。
4. 若 $N>0$ 且 $F=PN^3-D_{\rm vol}^2>0$，直接得 $G<P$。
5. 完全落入第 5 节两个局部盒之一时使用局部证明。其余情况沿最长参数区间平分，两个闭半盒均须处理。

先统一二分 16 层，再独立处理剩下的子树。端点是精确的二进有理数，每次二分都检查半径能否整除。任何未解决的盒到达第 110 层都会使程序失败。

## 4. 整数计算为什么能证明整个盒上的界

把每个参数写成中点加半径乘 $z_i$，其中 $|z_i|\le1$。程序用 $S=2^{56}$ 为公共分母。类型 `T` 存储常数项、五个一次项、十五个二次项和非负误差半径。以下计算公式用除以 $S$ 后的实数表示。

若 $U=c+L+Q$，用 $\ell,q$ 表示 $L,Q$ 各自的系数绝对值之和。程序维护的断言是实际函数与 $U$ 相差至多 $\rho$，因此上下界可取 $c\pm(\ell+q+\rho)$。在两个局部盒中还维护更强的断言，即差函数有绝对收敛的幂级数，**全部误差系数的绝对值之和**至多为 $\rho$。这种系数范数满足乘积的范数不超过各自范数之积。

- 加减法直接加误差。乘法保留到二次，丢掉的项和输入误差合计不超过
  $$
  |c_1|\rho_2+|c_2|\rho_1+
  \ell_1(q_2+\rho_2)+\ell_2(q_1+\rho_1)+(q_1+\rho_1)(q_2+\rho_2).
  $$
  半径向上取整。每个保留系数先在宽整数中求和，最后就近取整一次，共 $21$ 个系数，故再加 $11/S$ 足够。乘精确的二进有理常数也用此取整界。
- 对倒数，任选程序算出的二次多项式 $Z$，重新计算 $1-Za$ 的误差连同多项式的范数上界 $R$。若 $a$ 的下界 $m>0$，则 $|1/a-Z|\le R/m$。在局部幂级数范数中，将 $a$ 写成正的存储常数加扰动，几何级数同样给出 $\|1/a\|\le1/m$。
- 对平方根，先取二次多项式 $Z$，令 $m$ 是 $Z$ 的正下界，$R$ 是 $Z^2-a$ 的范数上界。只在 $R\le m^2$ 时采用半径 $R/m$，向上取整。逐点界由有理化立即可得。对局部的强断言，令 $E=Z^2-a$。利用
  $$
  Z-\sqrt a=\sum_{j\ge1} b_j E^j Z^{1-2j},
  \qquad 1-\sqrt{1-x}=\sum_{j\ge1}b_jx^j,
  $$
  其中 $b_j\ge0$ 且 $\sum b_j=1$。因 $\|Z^{-1}\|\le1/m$，第 $j$ 项范数至多为 $b_j(R/m)(R/m^2)^{j-1}$，求和即得结论。对一般盒，还可以对区间的两个端点分别取整数平方根，向外取整。局部盒只使用幂级数界。
- 对五组多项式统一除以 $1024$，所以对应权重改为 $2^{20}w_m/3$，并在 $B$ 的分子计算后相乘。[精确检查程序](scripts/check_four_point.py) 对 $\sqrt3$ 的两个有理端点平方，验证 $C/15$ 和五个缩放权重都在相应整数编码的一个单位以内。
- 每个模型的总范数上限为 $60$。两个模型相加时中间值最多为 $120S<2^{63}$，乘法的宽整数中间值由两个系数绝对值和的乘积控制。乘法为系数及半径的取整额外预留 $32$ 个单位。求逆和开方时先比较宽整数再作半径除法。超过范围的盒必须细分。整数平方根从 $8S$ 开始牛顿迭代，所有被开方数均不超过 $60 S^2$。计时用的浮点数不参与任何数学判断。

## 5. 两个取等点附近

设 $h=2^{-16}$。以 $(0,0,0,0,0)$ 和 $(0,0,0,0,1)$ 为中心，分别取半径 $h$ 的五维闭盒。前者是一个对径点对加另外两根正交轴上的点，后者是正方形。程序验证两盒均有 $N>0$。

对每个中心，取 $\varepsilon^2=0$，按五个坐标方向分别作一次精确代入。具体地，$A,B$ 的一阶表示为 $(2u,2v,\pm1)$，$C$ 为 $(1,0,2t)$。在第一处 $D=(-2w,1,2s)$，在第二处令 $w$ 表示相对于 1 的增量，则 $D=(-1,-w,2s)$。各面两倍面积的平方的常数项是 $3$ 或 $4$，所以开方只需
$\sqrt{a+b\varepsilon}=\sqrt a+b\varepsilon/(2\sqrt a)$。
检查程序用 $\mathbb Q(\sqrt3)[\varepsilon]/(\varepsilon^2)$ 直接对所有边和面求值，得到两处均有 $F=0$ 和 $\nabla F=0$。

在局部盒中，令参数等于中心加 $hz$。设程序输出的二次项整数多项式为 $Q_*$，误差整数为 $R_*$。因真实常数项和一次项精确为零，从第 4 节的强断言中只取次数至少为二的误差项，可得

$$
S F \ \ge\ Q_*(z)-R_*\|z\|_\infty^2.
$$

这是因为每个次数至少为二的单项式的绝对值都不超过 $\|z\|_\infty^2$。两行的 $R_*$ 分别是 $2683129$ 和 $1124736$。[MidpointQuadratics.lean](Protect4/MidpointQuadratics.lean) 用平方非负证明两行都满足

$$
Q_*(z)\ \ge\ (R_*+1)\sum_{i=1}^5 z_i^2 .
$$

因此除中心外 $F>0$。Python 程序还对本次运行实际输出的 $Q_*-R_*I$ 作有理数消元，逐个检查五个主元为正。两中心的非对角内积只有 $0,-1$。结合其余盒的严格界，四点引理成立，从而定理得证。

## 6. 复现

在仓库根目录执行下面两行。需要支持 128 位整数和 OpenMP 的 GCC，以及 Python 3。脚本只使用 Python 标准库。

```bash
g++ -std=c++20 -O3 -march=native -fopenmp -fsanitize=signed-integer-overflow -fno-sanitize-recover=all scripts/four_point.cpp -o /tmp/protect4-cover
OMP_NUM_THREADS=12 python3 scripts/check_four_point.py /tmp/protect4-cover
```

本次完整运行在初始 $65536$ 个闭盒中留下 $4672$ 个待细分盒。最终共有 **4,948,693** 个末端盒，其中 **24** 个由局部证明覆盖，未决盒 **0** 个，最大深度 **98**。两行局部数据依次为中心编号、误差整数、按 $i\le j$ 字典序排的十五个二次单项式系数。

```text
local 0 2683129 27170007 39121461 0 0 -27700976 27170007 0 0 -27698986 39886954 -72550493 0 39886954 0 12558954
local 1 1124736 21854208 0 0 0 0 160583168 0 0 41706496 89019392 -156185088 0 89019392 0 10037248
DONE 4672 leaves 4948693 local 24 fail 0
```

如需单独检查 Lean 部分，可在项目依赖就绪后运行 `lake build Protect4.ConjectureAssembly Protect4.LocalMinorant Protect4.MidpointQuadratics`。其中 `protect4Conjecture_of_four_point` 的参数 `FourPointBound` 正是第 1 节的四点引理。

## 7. Lean 重放进度

目前已用 Lean 4.36.0 证明下列结论。几何定理和余项条件可通过 [MidpointReplay.lean](Protect4/MidpointReplay.lean) 导入，较大的分区证明单独编译。

| 定理 | 已证明的内容 |
|---|---|
| `Midpoint.exists_chart` | 任意四个单位向量经置换后，在最长边坐标域内有一组完全相同的内积。证明包含重合点和极点。 |
| `Midpoint.four_point_of_cover` | 参数域上的严格界加上两个中心的精确取值，可以推出 `FourPointBound`。 |
| `Midpoint.Eval.positive_sound` | 若模型下界为正，则对应闭盒上处处有 $F>0$。模型包含五组多项式、面积、行列式及全部取整误差。 |
| `Midpoint.local_sound` | 若局部归一化二次余项满足 `RemainderBound b`，则相应局部盒去掉中心后满足严格界。 |
| `Midpoint.region_strict` | 在 $[0,1/64]\times[0,1/32]^3\times[1/4,9/32]$ 上处处有 $G<P$，没有额外数学假设。 |
| `Midpoint.conjecture_of_shards` | 若两个局部余项界成立，并且固定检查器接受覆盖根盒的每一个分区，则 `Protect4Conjecture` 成立。 |

[MidpointRegion.lean](Protect4/MidpointRegion.lean) 对应外部树从根到第 30 层的路径 `111100000000010000000000000000`。按第 1、2、3 号轴依次平分后得到 8 个分区，包含 45 个末端盒。每个分区都由 `decide +kernel` 检查。通过 `Bulk.exists_mem_shard` 和 `Bulk.verify_sound` 合并，得到全区间的结论。[MidpointLeaf.lean](Protect4/MidpointLeaf.lean) 给出了其中一个盒的独立短例。两者重叠，计数时只算一次。

本次在依赖已编译的条件下，45 盒的模块耗时约 220 秒，峰值常驻内存约 10.4 GiB。该区域的叶子均使用体积判据。实际计算成本随判据和分区大小改变。较重的区域模块没有放进默认入口。

### 提取并重放一个分区

先按第 6 节编译 C++ 程序。导出目标必须是新文件。路径中 0 表示左半盒，1 表示右半盒。以下例子从已验证的区域内再取一个包含三个叶子的子树。

```bash
lake build Protect4.MidpointReplay Protect4.MidpointLeaf
lake build Protect4.MidpointRegion
OMP_NUM_THREADS=12 /tmp/protect4-cover --tree /tmp/protect4-midpoint.bin
python3 scripts/midpoint_tree.py /tmp/protect4-midpoint.bin
python3 scripts/midpoint_tree.py /tmp/protect4-midpoint.bin --path 1111000000000100000000000000000000 --lean > /tmp/Selected.lean
lake env lean /tmp/Selected.lean
```

[提取脚本](scripts/midpoint_tree.py) 从根盒沿路径生成 Lean 中的分区表达式。二进制树按前序排列，每个结点一个字节。0 至 4 是切分轴，5 至 7 分别是体积、面积、直径判据，8 至 14 排除不在参数域内的点，15 和 16 只验证盒子包含于相应局部邻域。最后两种情形仍需应用余项定理。

本次导出共 9,897,385 字节，最大深度 98。SHA-256 为 `254a1a2154741d5e229c82463606578879a0b09c627e556e0b117b053b66be73`。外部树提供分割和判据提示。Lean 重新计算各项界，不能凭导出程序的成功状态推出全域定理。

### 高精度重放

50 位检查器在前序遍历中第一个深度 98 的体积叶上返回 `false`。这只说明区间下界不足以判定符号。[Wide.lean](Protect4/Wide.lean) 保持原有取值范围，将小数位数提高到 80，并扩大整数平方根初值计算的范围。[WideReplay.lean](Protect4/WideReplay.lean) 重新证明了五个权重和常数的包围区间，以及各个判据的可靠性。两个版本的定点数编码不同，应从根盒和分割路径重新构造盒子。

[WideFast.lean](Protect4/WideFast.lean) 的 `Protect4.Midpoint.High.Fast.correct` 证明可执行的整数函数与 80 位带证明的检查器在任意标签和盒子上相等。`retry_sound` 允许拒绝的叶子继续沿最长轴平分，两个子盒均通过后才能接受。[WideDeep.lean](Protect4/WideDeep.lean) 的 `deep_strict` 用内核直接证明上述深度 98 叶子上的严格界，无需额外细分。可用以下命令重放该叶子。

```bash
lake build Protect4.WideDeep
python3 scripts/midpoint_tree.py /tmp/protect4-midpoint.bin --wide --path 00001101111011110111101111011110111101111011110111101111011110111101111011110111101011011010111000 > /tmp/Deep.lean
lake env lean /tmp/Deep.lean
```

`Fast.conjecture_of_verified_shards` 仍以全部分区通过和两个 `RemainderBound` 为前提。`#eval` 可以用来筛查分区，不能替代这些前提的证明。
