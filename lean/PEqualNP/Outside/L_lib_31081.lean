import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_31081

abbrev N_adj : List (List ℕ) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [0, 35], [0, 1]]

def nV : Nat := 36
def sV : Nat := 0
def tV : Nat := 10
def allMask : Nat := 68719476735
def isDefMask : Nat := 68719476735
def basePacked : Nat := 69480443347149741447425888069965385364588157305716730665825498754273717133394431893192582800629534173755506703130422678704204819012675284725473030291332799341899650281174083648141521558571885929377541568638483000551543904267595055227607117361351523127067421139135912915930780573869488833835718128144545168877141941284233458222303220243366908076286467312472790637471589887874433030
def initDom : Nat := 682094244235082726075392112829033393936214911522541999874126807269533276506495795858039634666081530676370612850898387638278952602320117297549247855960801903091113355003881184265737368172767814743313410598208176319193083712311030016729168207054728063249098477150902271149559751984646745847183485419294922481536643115334814371211522425600425794984989275918213053896644868138095368042256007160

def getDom (dom v : Nat) : Nat := (dom >>> (v * nV)) &&& allMask
def baseRow (u : Nat) : Nat := (basePacked >>> (u * nV)) &&& allMask

def restrictDom (dom v keep : Nat) : Nat :=
  dom ^^^ (((getDom dom v &&& (allMask ^^^ (keep &&& allMask))) <<< (v * nV)))

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

def closedU (dom x u : Nat) : Bool :=
  !x.testBit u || ((baseRow u &&& x) != 0) ||
    (isDefMask.testBit u && (let du := getDom dom u; (du &&& x) == du))

def closed (dom x : Nat) : Bool := allBelow nV (closedU dom x)

def closedExcept (dom v x : Nat) : Bool :=
  allBelow nV (fun u => u == v || closedU dom x u)

inductive PTree
  | win (a b : Nat)
  | abs (v : Nat)
  | shr (v a b : Nat) (k : PTree)
  | spl (v m : Nat) (l r : PTree)

def check (dom : Nat) : PTree → Bool
  | .win a b =>
      a.testBit sV && b.testBit tV && ((a &&& b) == 0) && closed dom a && closed dom b
  | .abs v =>
      (v < nV) && isDefMask.testBit v && (getDom dom v == 0)
  | .shr v a b k =>
      (v < nV) && isDefMask.testBit v && a.testBit sV && b.testBit tV && ((a &&& b) == 0) &&
      if a.testBit v then
        closedExcept dom v a && closed dom b &&
          check (restrictDom dom v (allMask ^^^ (a &&& allMask))) k
      else
        b.testBit v && closed dom a && closedExcept dom v b &&
          check (restrictDom dom v (allMask ^^^ (b &&& allMask))) k
  | .spl v m l r =>
      (v < nV) && isDefMask.testBit v &&
      check (restrictDom dom v (m &&& allMask)) l &&
      check (restrictDom dom v (allMask ^^^ (m &&& allMask))) r

def proofTree : PTree :=
  (.shr 1 3 68719476732 (.shr 3 13 68719476722 (.shr 5 53 68719476682 (.shr 6 22906490965 45812985514 
  (.shr 7 213 68719476522 (.shr 9 853 68719475882 (.shr 11 68719473323 3412 (.shr 13 68719463083 13652 
  (.shr 15 68719422123 54612 (.shr 17 68719258283 218452 (.shr 19 68718602923 873812 (.shr 21 68715981483 3495252 
  (.shr 23 68705495723 13981012 (.shr 25 68663552683 55924052 (.shr 27 68495780523 223696212 (.shr 29 67824691883 894784852 
  (.shr 31 65140337323 3579139412 (.shr 33 54402919083 14316557652 (.shr 34 11453246123 22906492244 
  (.shr 35 11453246123 57266230612 (.shr 1 22906490883 45812985512 (.shr 3 22906490893 45812985842 
  (.shr 4 22906490903 45812985512 (.shr 5 22906490933 45812985802 (.shr 7 22906491093 45812985642 
  (.shr 8 22906491223 45812985512 (.shr 8 34359738709 28633116330 (.shr 9 22906491733 45812985002 
  (.shr 28 45812982443 357915988 (.shr 34 45812982443 22906494292 (.spl 34 8589934592 (.shr 8 511 34359737856 
  (.shr 9 34359739391 31496426496 (.shr 31 37223050239 31496426496 (.shr 33 11453245781 57266230954 
  (.shr 35 20043180885 48676295680 (.shr 35 11453244075 57266232660 (.shr 1 20043180717 48676296018 
  (.shr 3 20043180725 48676296010 (.shr 5 20043180757 48676295978 (.shr 7 20043180885 48676295850 
  (.shr 8 54402918741 14316557994 (.shr 33 20043180245 14316558080 (.shr 33 20043180597 14316557760 
  (.shr 33 20043180685 14316557680 (.shr 33 14316552535 54402922152 (.win 20043180707 14316557660)))))))))))))))) 
  (.shr 8 42949673301 24338151082 (.spl 8 168 (.shr 34 511 34359737856 (.shr 6 45812984405 22906492330 
  (.shr 7 45812984661 22906492074 (.shr 32 429 8589934080 (.shr 35 429 68719476224 (.shr 9 22906491735 45812985000 
  (.spl 3 42949674306 (.shr 31 20043180725 48676296010 (.shr 11 22906489525 45812987210 (.shr 13 22906481333 45812995402 
  (.shr 15 22906448565 45813028170 (.shr 17 22906317493 45813159242 (.shr 19 22905793205 45813683530 
  (.shr 21 22903696053 45815780682 (.shr 23 22895307445 45824169290 (.shr 25 22861753013 45857723722 
  (.shr 27 22727535285 45991941450 (.shr 29 22190664373 46528812362 (.shr 9 22906499765 45812976970 
  (.shr 9 22906520245 45812954442 (.shr 9 22906602165 45812864330 (.shr 9 22906929845 45812503882 
  (.shr 9 22908240565 45811062090 (.shr 9 22913483445 45805294922 (.shr 9 22934454965 45782226250 
  (.shr 9 23018341045 45689951562 (.shr 9 23353885365 45320852810 (.shr 9 24696062645 43844457802 
  (.spl 34 128 (.shr 6 127 34359738240 (.shr 7 37223050091 31496426624 (.shr 7 42949673837 25769802880 
  (.shr 8 45812984191 22906492544 (.shr 5 469 68719476266 (.shr 3 437 68719476298 (.shr 33 34359738581 17179868970 (.win 11453246197 57266230538)))))))) 
  (.shr 4 45812984725 22906492010 (.shr 5 45812984021 22906492714 (.shr 8 469 68719476266 (.shr 33 365 17179868800 
  (.shr 35 365 68719476352 (.shr 1 365 68719476354 (.spl 3 34359739650 (.shr 9 30064771829 37938877706 
  (.shr 33 11453246197 57266230538 (.spl 5 34359738368 (.shr 3 34359738421 17179869130 (.shr 33 11453246423 57266230312 
  (.shr 34 34359738381 34359738354 (.shr 1 45812984803 22906491928 (.win 11453246125 57266230610))))) 
  (.shr 9 57266230229 11453246506 (.shr 1 685 68719476050 (.win 989 68719475746)))))) 
  (.spl 7 34359738368 (.shr 33 11453246295 57266230440 (.shr 1 11453246125 57266230610 (.shr 5 34359738581 17179868970 
  (.shr 33 34359738421 17179869130 (.shr 34 45812984803 22906491928 (.shr 3 45812983821 22906492578 (.win 11453246133 57266230602))))))) 
  (.shr 9 34359739221 28633115818 (.spl 1 336 (.shr 31 20043180717 48676296018 (.win 25769804461 37938877778)) 
  (.shr 34 45812984803 22906491928 (.shr 9 989 68719475746 (.shr 3 45812983821 22906492578 (.win 25769804469 37938877770)))))))))))))))))))))))))))))))))))) 
  (.shr 8 22906491253 45812985482 (.shr 34 45812984461 22906492272 (.shr 5 42949673013 24338149002 
  (.spl 34 128 (.shr 6 127 34359738240 (.shr 8 45812984191 22906492544 (.shr 5 469 68719476266 (.shr 3 469 68719476234 
  (.shr 32 28633115349 40086361386 (.shr 31 20043180757 48676295978 (.shr 7 37223050091 31496426624 
  (.shr 1 397 68719476338 (.shr 9 725 57266230570 (.shr 11 387 3708 (.shr 11 31496424149 37223052586 
  (.shr 13 41518009047 13608 (.shr 13 31496415957 37223060778 (.shr 15 41517984471 54568 (.shr 15 31496383189 37223093546 
  (.shr 17 41517886167 218408 (.shr 17 31496252117 37223224618 (.shr 19 41517492951 873768 (.shr 19 31495727829 37223748906 
  (.shr 21 41515920087 3495208 (.shr 21 31493630677 37225846058 (.shr 23 41509628631 13980968 (.shr 23 31485242069 37234234666 
  (.shr 25 41484462807 55924008 (.shr 25 31451687637 37267789098 (.shr 27 41383799511 223696168 (.shr 27 31317469909 37402006826 
  (.shr 29 40981146327 894784808 (.shr 29 30780598997 37938877738 (.shr 31 35075566295 3579139368 
  (.shr 33 37223049431 14316558120 (.shr 33 11453246165 57266230570 (.shr 7 34359738581 17179868970 
  (.shr 9 34359739221 28633115818 (.shr 35 11453245655 57266231080 (.shr 7 35075566379 33643910356 
  (.shr 7 36686179115 32033297620 (.shr 7 37088832299 31630644436 (.shr 7 37189495595 31529981140 
  (.shr 7 37214661419 31504815316 (.shr 7 37220952875 31498523860 (.shr 7 37222525739 31496950996 
  (.shr 7 37222918955 31496557780 (.shr 7 37223017259 31496459476 (.shr 7 37223041835 31496434900 (.win 11453244287 57266232448)))))))))))))))))))))))))))))))))))))))))))))) 
  (.shr 4 45812984725 22906492010 (.shr 5 45812984021 22906492714 (.shr 8 469 68719476266 (.shr 35 349 68719476384 
  (.shr 1 349 68719476386 (.shr 31 20043180717 48676296018 (.shr 33 11453246125 57266230610 (.shr 9 57266230229 11453246506 
  (.shr 9 685 68719476050 (.shr 1 11453246435 57266230296 (.shr 3 11453244243 57266232332 (.shr 3 11453245491 57266231244 
  (.shr 11 22906489847 45812986888 (.shr 11 51539610285 14316557650 (.shr 13 31496415917 37223060818 
  (.shr 13 28633107117 34359752018 (.shr 15 31496383149 37223093586 (.shr 15 28633082541 34359792978 
  (.shr 17 31496252077 37223224658 (.shr 17 28632984237 34359956818 (.shr 19 31495727789 37223748946 
  (.shr 19 28632591021 34360612178 (.shr 21 31493630637 37225846098 (.shr 21 28631018157 34363233618 
  (.shr 23 31485242029 37234234706 (.shr 23 28624726701 34373719378 (.shr 25 31451687597 37267789138 
  (.shr 25 28599560877 34415662418 (.shr 27 31317469869 37402006866 (.shr 27 28498897581 34583434578 
  (.shr 29 30780598957 37938877778 (.win 32391211693 35254523218))))))))))))))))))))))))))))))))))))))))))) 
  (.shr 32 28633114965 40086361770 (.shr 33 11453245781 57266230954 (.shr 31 54402918741 14316557994 
  (.shr 30 7158278485 61561198250 (.shr 34 45812984149 22906492586 (.shr 9 1023 34359737344 (.shr 1 42949672963 24338150400 
  (.shr 7 42949673215 24338150400 (.shr 9 42949673837 25769802880 (.shr 35 11453244075 57266232660 
  (.shr 11 42949676031 24338150400 (.spl 3 1344 (.shr 11 22906489525 45812987210 (.shr 13 22906481333 45812995402 
  (.shr 15 22906448565 45813028170 (.shr 17 22906317493 45813159242 (.shr 19 22905793205 45813683530 
  (.shr 21 22903696053 45815780682 (.shr 23 22895307445 45824169290 (.shr 25 22861753013 45857723722 
  (.shr 27 22727535285 45991941450 (.shr 29 22190664373 46528812362 (.shr 9 22906499765 45812976970 
  (.shr 9 22906520245 45812954442 (.shr 9 22906602165 45812864330 (.shr 9 22906929845 45812503882 
  (.shr 9 22908240565 45811062090 (.shr 9 22913483445 45805294922 (.shr 9 22934454965 45782226250 
  (.shr 9 23018341045 45689951562 (.shr 9 23353885365 45320852810 (.win 24696062645 43844457802)))))))))))))))))))) 
  (.spl 1 1360 (.shr 31 20043180717 48676296018 (.shr 33 11453246125 57266230610 (.shr 13 31496415917 37223060818 
  (.shr 13 51539618477 14316557650 (.shr 15 31496383149 37223093586 (.shr 17 31496252077 37223224658 
  (.shr 19 31495727789 37223748946 (.shr 21 31493630637 37225846098 (.shr 23 31485242029 37234234706 
  (.shr 25 31451687597 37267789138 (.shr 27 31317469869 37402006866 (.shr 29 30780598957 37938877778 
  (.shr 27 32391211693 35254523218 (.shr 25 28498897581 34583434578 (.shr 23 28599560877 34415662418 
  (.shr 21 28624726701 34373719378 (.shr 19 28631018157 34363233618 (.shr 17 28632591021 34360612178 
  (.shr 15 28632984237 34359956818 (.shr 13 28633082541 34359792978 (.shr 11 28633107117 34359752018 
  (.shr 3 22906489525 45812987210 (.win 22906489485 13650))))))))))))))))))))))) 
  (.spl 5 1280 (.shr 31 20043180757 48676295978 (.shr 11 31496424149 37223052586 (.shr 13 31496415957 37223060778 
  (.shr 15 31496383189 37223093546 (.shr 17 31496252117 37223224618 (.shr 19 31495727829 37223748906 
  (.shr 21 31493630677 37225846058 (.shr 23 31485242069 37234234666 (.shr 25 31451687637 37267789098 
  (.shr 27 31317469909 37402006826 (.shr 29 30780598997 37938877738 (.shr 9 65856172757 2863303978 
  (.shr 9 31496454869 37223019818 (.shr 9 31496536789 37222929706 (.shr 9 31496864469 37222569258 
  (.shr 9 31498175189 37221127466 (.shr 9 31503418069 37215360298 (.shr 9 31524389589 37192291626 
  (.shr 9 31608275669 37100016938 (.shr 9 31943819989 36730918186 (.win 32212255445 35433479466))))))))))))))))))))) 
  (.spl 34 2147483648 (.shr 29 43665501183 25053975552 (.shr 3 22190664373 46528812362 (.shr 35 22190664703 46528812032 
  (.shr 1 22190664333 46528812402 (.shr 5 22190664533 46528812074 (.shr 7 22190664533 46528812202 
  (.shr 8 65140336981 3579139754 (.shr 31 22190663893 3579139840 (.shr 31 22190664245 3579139520 
  (.shr 31 22190664333 3579139440 (.shr 35 2863311195 65856165536 (.shr 31 3579138423 56550403720 (.win 22190664323 3579139452))))))))))))) 
  (.shr 3 45097156623 23264408576 (.shr 8 45097157119 23264408576 (.shr 29 65140336981 3579139754 
  (.shr 28 1789569365 66929907370 (.spl 3 536870912 (.shr 11 22906489525 45812987210 (.shr 13 22906481333 45812995402 
  (.shr 15 22906448565 45813028170 (.shr 17 22906317493 45813159242 (.shr 19 22905793205 45813683530 
  (.shr 21 22903696053 45815780682 (.shr 23 22895307445 45824169290 (.shr 25 22861753013 45857723722 
  (.shr 27 22727535285 45991941450 (.shr 34 2863303339 31496435028 (.shr 13 42949684223 24338158592 
  (.shr 34 2863278763 31496459604 (.shr 15 42949716991 24338191360 (.shr 34 2863180459 31496557908 
  (.shr 17 42949848063 24338322432 (.shr 34 2862787243 31496951124 (.shr 19 42950372351 24338846720 
  (.shr 34 2861214379 31498523988 (.shr 21 42952469503 24340943872 (.shr 34 2854922923 31504815444 
  (.shr 23 42960858111 24349332480 (.shr 34 2829757099 31529981268 (.shr 25 42994412543 24382886912 
  (.shr 34 2729093803 31630644564 (.shr 27 43128630271 24517104640 (.win 2326440619 32033297748)))))))))))))))))))))))))) 
  (.spl 3 134217728 (.shr 11 22906489525 45812987210 (.shr 13 22906481333 45812995402 (.shr 15 22906448565 45813028170 
  (.shr 17 22906317493 45813159242 (.shr 19 22905793205 45813683530 (.shr 21 22903696053 45815780682 
  (.shr 23 22895307445 45824169290 (.shr 25 22861753013 45857723722 (.shr 28 2863303339 357922132 
  (.shr 34 2863303339 31496435028 (.shr 13 42949684223 24338158592 (.shr 28 2863278763 357946708 
  (.shr 34 2863278763 31496459604 (.shr 15 42949716991 24338191360 (.shr 28 2863180459 358045012 
  (.shr 34 2863180459 31496557908 (.shr 17 42949848063 24338322432 (.shr 28 2862787243 358438228 
  (.shr 34 2862787243 31496951124 (.shr 19 42950372351 24338846720 (.shr 28 2861214379 360011092 
  (.shr 34 2861214379 31498523988 (.shr 21 42952469503 24340943872 (.shr 28 2854922923 366302548 
  (.shr 34 2854922923 31504815444 (.shr 23 42960858111 24349332480 (.shr 28 2829757099 391468372 
  (.shr 34 2829757099 31529981268 (.shr 25 42994412543 24382886912 (.shr 34 2729093803 31630644564 (.win 402653197 28510082048))))))))))))))))))))))))))))))) 
  (.spl 3 33554432 (.shr 11 22906489525 45812987210 (.shr 13 22906481333 45812995402 (.shr 15 22906448565 45813028170 
  (.shr 17 22906317493 45813159242 (.shr 19 22905793205 45813683530 (.shr 21 22903696053 45815780682 
  (.shr 23 22895307445 45824169290 (.shr 34 2863303339 31496435028 (.shr 35 2863303339 65856173396 
  (.shr 13 42949684223 24338158592 (.shr 34 2863278763 31496459604 (.shr 35 2863278763 65856197972 
  (.shr 15 42949716991 24338191360 (.shr 34 2863180459 31496557908 (.shr 35 2863180459 65856296276 
  (.shr 17 42949848063 24338322432 (.shr 34 2862787243 31496951124 (.shr 35 2862787243 65856689492 
  (.shr 19 42950372351 24338846720 (.shr 34 2861214379 31498523988 (.shr 35 2861214379 65858262356 
  (.shr 21 42952469503 24340943872 (.shr 34 2854922923 31504815444 (.shr 23 42960858111 24349332480 
  (.shr 35 2829757099 65889719636 (.shr 35 22934454287 45782225920 (.shr 31 2863311191 65856165544 
  (.shr 1 65884127235 2832553640 (.win 22917677069 45785022450))))))))))))))))))))))))))))) 
  (.spl 3 8388608 (.shr 11 22906489525 45812987210 (.shr 13 22906481333 45812995402 (.shr 15 22906448565 45813028170 
  (.shr 17 22906317493 45813159242 (.shr 19 22905793205 45813683530 (.shr 21 22903696053 45815780682 
  (.shr 34 2863303339 31496435028 (.shr 35 2863303339 65856173396 (.shr 13 42949684223 24338158592 
  (.shr 34 2863278763 31496459604 (.shr 35 2863278763 65856197972 (.shr 15 42949716991 24338191360 
  (.shr 34 2863180459 31496557908 (.shr 35 2863180459 65856296276 (.shr 17 42949848063 24338322432 
  (.shr 34 2862787243 31496951124 (.shr 35 2862787243 65856689492 (.shr 19 42950372351 24338846720 
  (.shr 34 2861214379 31498523988 (.shr 21 42952469503 24340943872 (.shr 35 2854922923 65864553812 
  (.shr 35 22913482767 45805294592 (.shr 31 2863311191 65856165544 (.shr 1 65863155715 2855622312 (.win 22909288461 45805993970))))))))))))))))))))))))) 
  (.spl 3 2097152 (.shr 11 22906489525 45812987210 (.shr 13 22906481333 45812995402 (.shr 15 22906448565 45813028170 
  (.shr 17 22906317493 45813159242 (.shr 19 22905793205 45813683530 (.shr 34 2863303339 31496435028 
  (.shr 35 2863303339 65856173396 (.shr 13 42949684223 24338158592 (.shr 34 2863278763 31496459604 
  (.shr 35 2863278763 65856197972 (.shr 15 42949716991 24338191360 (.shr 34 2863180459 31496557908 
  (.shr 35 2863180459 65856296276 (.shr 17 42949848063 24338322432 (.shr 34 2862787243 31496951124 
  (.shr 19 42950372351 24338846720 (.shr 35 2861214379 65858262356 (.shr 35 22908239887 45811061760 
  (.shr 31 2863311191 65856165544 (.shr 1 65857912835 2861389480 (.win 22907191309 45811236850))))))))))))))))))))) 
  (.spl 3 524288 (.shr 11 22906489525 45812987210 (.shr 13 22906481333 45812995402 (.shr 15 22906448565 45813028170 
  (.shr 17 22906317493 45813159242 (.shr 34 2863303339 31496435028 (.shr 35 2863303339 65856173396 
  (.shr 13 42949684223 24338158592 (.shr 34 2863278763 31496459604 (.shr 35 2863278763 65856197972 
  (.shr 15 42949716991 24338191360 (.shr 34 2863180459 31496557908 (.shr 17 42949848063 24338322432 
  (.shr 35 2862787243 65856689492 (.shr 35 22906929167 45812503552 (.shr 31 2863311191 65856165544 
  (.shr 1 65856602115 2862831272 (.win 22906667021 45812547570))))))))))))))))) (.spl 34 536870912 
  (.shr 27 43128630271 24517104640 (.shr 27 2326440619 32033297748 (.shr 35 22727535615 45991941120 
  (.shr 1 22727535245 45991941490 (.shr 5 22727535445 45991941162 (.shr 7 22727535445 45991941290 
  (.shr 8 67824691541 894785194 (.shr 29 22727534805 894785280 (.shr 29 22727535157 894784960 (.shr 29 894779735 57087276712 (.win 22727535235 894784892))))))))))) 
  (.shr 8 45634028031 22995973120 (.shr 27 67824691541 894785194 (.shr 32 2326440619 6263493972 (.shr 11 45634030591 22995973120 
  (.spl 11 22906486784 (.shr 3 22906489525 45812987210 (.shr 35 22906489855 45812986880 (.shr 31 2863311191 65856165544 
  (.shr 1 65856161795 2863314600 (.shr 1 22906489485 45812987250 (.shr 5 22906488893 45812987522 
  (.shr 7 22906489045 45812987434 (.win 22906489685 45812987050)))))))) (.shr 28 2863303339 357922132 
  (.shr 34 2863303339 31496435028 (.shr 35 2863303339 65856173396 (.shr 13 42949684223 24338158592 
  (.shr 1 22906499075 45812977320 (.shr 3 22906499085 45812977314 (.shr 5 22906499125 45812977290 
  (.shr 7 22906499285 45812977194 (.shr 8 22906499415 45812977320 (.shr 9 22906499925 45812976810 
  (.shr 13 447383893 68182619818 (.spl 13 357892096 (.shr 3 22906481333 45812995402 (.shr 35 22906481663 45812995072 
  (.shr 31 2863311191 65856165544 (.shr 1 65856153603 2863322792 (.shr 1 22906481293 45812995442 
  (.shr 5 22906480701 45812995714 (.shr 7 22906480853 45812995626 (.win 22906481493 45812995242)))))))) 
  (.shr 28 2863278763 357946708 (.shr 34 2863278763 31496459604 (.shr 35 2863278763 65856197972 (.shr 15 42949716991 24338191360 
  (.shr 1 22906519555 45812954792 (.shr 3 22906523661 45812952738 (.shr 5 22906523701 45812952714 
  (.shr 7 22906523861 45812952618 (.shr 8 22906519895 45812954792 (.shr 9 22906524501 45812952234 
  (.shr 15 447359317 68182660778 (.spl 15 357826560 (.shr 3 22906448565 45813028170 (.shr 35 22906448895 45813027840 
  (.shr 31 2863311191 65856165544 (.shr 1 65856120835 2863355560 (.shr 1 22906448525 45813028210 
  (.shr 5 22906447933 45813028482 (.shr 7 22906448085 45813028394 (.win 22906448725 45813028010)))))))) 
  (.shr 34 2863180459 31496557908 (.shr 35 2863180459 65856296276 (.shr 1 22906601475 45812864680 
  (.shr 3 22906621965 45812854434 (.shr 5 22906622005 45812854410 (.shr 7 22906622165 45812854314 
  (.shr 8 22906601815 45812864680 (.shr 9 22906622805 45812853930 (.shr 17 45634202623 22996145152 
  (.shr 19 23084575373 873840 (.shr 21 68715981451 3495284 (.shr 23 68705495691 13981044 (.shr 25 68663552651 55924084 
  (.shr 27 68495780491 223696244 (.shr 29 40981146251 894784884 (.shr 31 35075566219 3579139444 (.shr 35 178948747 68540527988 
  (.spl 31 642 (.shr 35 2863180451 65856296284 (.spl 31 640 (.shr 5 2863137493 65856339242 (.shr 27 64603466111 3579139712 
  (.spl 19 2860690051 (.shr 34 2861214379 31498523988 (.spl 21 42950371971 (.shr 34 42952469503 24340943872 
  (.shr 17 2862787243 31496951124 (.shr 7 22906317013 45813159466 (.win 22906317653 45813159082)))) 
  (.spl 17 178257920 (.shr 34 2862787243 31496951124 (.shr 19 45634726911 22996669440 (.shr 5 68540956735 178476672 
  (.shr 5 68542267455 177034880 (.spl 23 2821368451 (.shr 34 2829757099 31529981268 
  (.spl 34 8388608 (.shr 21 2854922923 31504815444 (.shr 7 22903695573 45815780906 (.win 22903696213 45815780522))) 
  (.shr 25 42994412543 24382886912 (.shr 25 2729093803 31630644564 (.shr 5 68495779903 223696512 
  (.shr 7 22861752533 45857723946 (.win 22861753173 45857723562))))))) (.shr 5 68529334335 190142080 
  (.shr 8 68529334655 190142080 (.shr 23 24326963541 42966449834 (.shr 7 22895306965 45824169514 (.win 22895307605 45824169130)))))))))) 
  (.shr 7 22906317013 45813159466 (.win 22906317653 45813159082))))) (.shr 5 68539820095 179656320 
  (.shr 8 68539820415 179656320 (.shr 19 24337449301 42950721194 (.shr 7 22905792725 45813683754 (.win 22905793365 45813683370)))))))) 
  (.shr 35 2863311211 65856165504 (.shr 17 22906317823 45813158912 (.shr 34 2862787243 31496951124 
  (.shr 35 2862787243 65856689492 (.shr 19 22905793535 45813683200 (.shr 19 42950372351 24338846720 
  (.shr 34 2861214379 31498523988 (.shr 35 2861214379 65858262356 (.shr 21 22903696383 45815780352 
  (.shr 21 42952469503 24340943872 (.shr 34 2854922923 31504815444 (.shr 35 2854922923 65864553812 
  (.shr 23 22895307775 45824168960 (.shr 23 42960858111 24349332480 (.shr 34 2829757099 31529981268 
  (.shr 35 2829757099 65889719636 (.shr 25 22861753343 45857723392 (.shr 25 42994412543 24382886912 (.win 2729093803 31630644564))))))))))))))))))))) 
  (.shr 1 2863137453 65856339282 (.shr 1 2863180125 65856296610 (.shr 17 22906317821 45813158914 
  (.shr 34 2862787243 31496951124 (.shr 19 42950372351 24338846720 (.shr 1 65856602115 2862831272 
  (.shr 19 22905793533 45813683202 (.shr 34 2861214379 31498523988 (.shr 21 42952469503 24340943872 
  (.shr 1 65857912835 2861389480 (.shr 21 22903696381 45815780354 (.shr 34 2854922923 31504815444 
  (.shr 23 42960858111 24349332480 (.shr 1 65863155715 2855622312 (.shr 23 22895307773 45824168962 
  (.shr 34 2829757099 31529981268 (.shr 25 42994412543 24382886912 (.shr 25 2729093803 31630644564 
  (.shr 1 65884127235 2832553640 (.win 22861753341 45857723394))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def checkAll : Bool :=
  decide (sV < nV) && decide (tV < nV) && decide (allMask = 2 ^ nV - 1) &&
  allBelow nV (fun u => allBelow nV (fun w => !(baseRow u).testBit w || (N_adj.getD u []).elem w)) &&
  allBelow nV (fun v => !isDefMask.testBit v || decide ((N_adj.getD v []).length < 3)) &&
  allBelow nV (fun v => !isDefMask.testBit v ||
    allBelow nV (fun w => (w == v) || (N_adj.getD v []).elem w || (getDom initDom v).testBit w)) &&
  check initDom proofTree

theorem hCheckAll : checkAll = true := by decide +kernel

theorem allBelow_true : ∀ {k : Nat} {f : Nat → Bool}, allBelow k f = true → ∀ u < k, f u = true
  | 0, _, _, u, hu => absurd hu (Nat.not_lt_zero u)
  | _ + 1, _, h, u, hu =>
    let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    match Nat.lt_succ_iff_lt_or_eq.mp hu with
    | Or.inl hlt => allBelow_true h2 u hlt
    | Or.inr heq => heq ▸ h1

theorem hCheckParts :
    sV < nV ∧ tV < nV ∧ allMask = 2 ^ nV - 1 ∧
    allBelow nV (fun u => allBelow nV (fun w => !(baseRow u).testBit w || (N_adj.getD u []).elem w)) = true ∧
    allBelow nV (fun v => !isDefMask.testBit v || decide ((N_adj.getD v []).length < 3)) = true ∧
    allBelow nV (fun v => !isDefMask.testBit v ||
      allBelow nV (fun w => (w == v) || (N_adj.getD v []).elem w || (getDom initDom v).testBit w)) = true ∧
    check initDom proofTree = true := by
  have h := hCheckAll
  unfold checkAll at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, h4, h5, h6, h7⟩

theorem testBit_allMask (w : Nat) : allMask.testBit w = decide (w < nV) := by
  rw [hCheckParts.2.2.1, Nat.testBit_two_pow_sub_one]

theorem testBit_getDom (dom v w : Nat) (hw : w < nV) :
    (getDom dom v).testBit w = dom.testBit (v * nV + w) := by
  rw [getDom, Nat.testBit_and, Nat.testBit_shiftRight, testBit_allMask, decide_eq_true hw, Bool.and_true]

theorem testBit_getDom_ge (dom v w : Nat) (hw : nV ≤ w) :
    (getDom dom v).testBit w = false := by
  rw [getDom, Nat.testBit_and, testBit_allMask, decide_eq_false (Nat.not_lt.mpr hw), Bool.and_false]

theorem testBit_baseRow_ge (u w : Nat) (hw : nV ≤ w) :
    (baseRow u).testBit w = false := by
  rw [baseRow, Nat.testBit_and, testBit_allMask, decide_eq_false (Nat.not_lt.mpr hw), Bool.and_false]

theorem testBit_restrictDom (dom v keep u w : Nat) (hw : w < nV) :
    (restrictDom dom v keep).testBit (u * nV + w) =
      if u = v then (dom.testBit (u * nV + w) && keep.testBit w) else dom.testBit (u * nV + w) := by
  unfold restrictDom
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases huv : u = v
  · rw [ite_eq_left_iff.mpr (fun h => absurd huv h)]
    subst huv
    rw [decide_eq_true (Nat.le_add_right _ _), Bool.true_and, Nat.add_sub_cancel_left,
      Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and,
      testBit_getDom dom u w hw, testBit_allMask w, decide_eq_true hw, Bool.and_true]
    cases dom.testBit (u * nV + w) <;> cases keep.testBit w <;> rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h huv)]
    have hzero : (decide (u * nV + w ≥ v * nV) &&
        (getDom dom v &&& (allMask ^^^ (keep &&& allMask))).testBit (u * nV + w - v * nV)) = false := by
      rcases Nat.lt_or_gt_of_ne huv with hlt | hgt
      · have h1 : ¬ (u * nV + w ≥ v * nV) := by
          have h2 : (u + 1) * nV ≤ v * nV := Nat.mul_le_mul_right nV hlt
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hw _) h2)
        rw [decide_eq_false h1, Bool.false_and]
      · have h1 : nV ≤ u * nV + w - v * nV := by
          have h2 : (v + 1) * nV ≤ u * nV := Nat.mul_le_mul_right nV hgt
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.le_sub_of_add_le (Nat.le_trans (by rw [Nat.add_comm]; exact h2) (Nat.le_add_right _ _))
        rw [Nat.testBit_and, testBit_getDom_ge dom v _ h1, Bool.false_and, Bool.and_false]
    rw [hzero, Bool.xor_false]

theorem exists_bit_base (u x : Nat) (hne : (baseRow u &&& x) ≠ 0) :
    ∃ w < nV, (baseRow u).testBit w = true ∧ x.testBit w = true := by
  by_contra h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.zero_testBit, Nat.testBit_and]
  by_cases hw : w < nV
  · cases hb : (baseRow u).testBit w
    · rfl
    · cases hx : x.testBit w
      · rfl
      · exact False.elim (h ⟨w, hw, hb, hx⟩)
  · rw [testBit_baseRow_ge u w (Nat.not_lt.mp hw)]; rfl

theorem walk_of_step {M : List (List ℕ)} {x : Nat}
    (hStep : ∀ u < nV, x.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ x.testBit w = true)
    (u0 : Nat) (hu0 : u0 < nV) (hx0 : x.testBit u0 = true) :
    ∃ p : Nat → Nat, p 0 = u0 ∧ ∀ i, p i < nV ∧ x.testBit (p i) = true ∧ p (i + 1) ∈ M.getD (p i) [] := by
  let f : {u : Nat // u < nV ∧ x.testBit u = true} → {u : Nat // u < nV ∧ x.testBit u = true} :=
    fun ⟨u, hu, hxu⟩ =>
      let h := hStep u hu hxu
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.2⟩
  let g : Nat → {u : Nat // u < nV ∧ x.testBit u = true} :=
    Nat.rec ⟨u0, hu0, hx0⟩ (fun _ cur => f cur)
  refine ⟨fun i => (g i).1, rfl, fun i => ⟨(g i).2.1, (g i).2.2, ?_⟩⟩
  exact (Classical.choose_spec (hStep (g i).1 (g i).2.1 (g i).2.2)).2.1

theorem win_of_steps {M : List (List ℕ)} {a b : Nat}
    (has : a.testBit sV = true) (hbt : b.testBit tV = true) (hdisj : (a &&& b) = 0)
    (hA : ∀ u < nV, a.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ a.testBit w = true)
    (hB : ∀ u < nV, b.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ b.testBit w = true) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨p, hp0, hp⟩ := walk_of_step hA sV hCheckParts.1 has
  obtain ⟨q, hq0, hq⟩ := walk_of_step hB tV hCheckParts.2.1 hbt
  refine ⟨p, q, hp0, hq0, fun i => ⟨(hp i).2.2, (hq i).2.2⟩, fun i j heq => ?_⟩
  have h1 : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (hp i).2.1, heq, (hq j).2.1]; rfl
  rw [hdisj, Nat.zero_testBit] at h1
  exact Bool.false_ne_true h1

theorem step_of_closedU {M : List (List ℕ)} {extra : Nat → Nat} {dom x u : Nat}
    (hBase : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [])
    (hExM : ∀ v < nV, isDefMask.testBit v = true → extra v < nV ∧ extra v ∈ M.getD v [])
    (hDom : ∀ v < nV, isDefMask.testBit v = true → dom.testBit (v * nV + extra v) = true)
    (hu : u < nV) (hxu : x.testBit u = true) (hc : closedU dom x u = true) :
    ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ x.testBit w = true := by
  unfold closedU at hc
  rw [hxu] at hc
  rcases Bool.or_eq_true_iff.mp hc with h1 | h2
  · rw [Bool.not_true, Bool.false_or] at h1
    obtain ⟨w, hw, hbw, hxw⟩ := exists_bit_base u x (bne_iff_ne.mp h1)
    exact ⟨w, hw, hBase u hu w hw hbw, hxw⟩
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨hdef, hsub⟩
    obtain ⟨hexlt, hexM⟩ := hExM u hu hdef
    have hbit : (getDom dom u).testBit (extra u) = true := by
      rw [testBit_getDom dom u (extra u) hexlt]
      exact hDom u hu hdef
    have hbit2 : (getDom dom u &&& x).testBit (extra u) = true := by
      rw [beq_iff_eq.mp hsub]; exact hbit
    rw [Nat.testBit_and, hbit, Bool.true_and] at hbit2
    exact ⟨extra u, hexlt, hexM, hbit2⟩

theorem dom_restrict_sub {extra : Nat → Nat} {dom v mask : Nat}
    (hExLt : ∀ u < nV, isDefMask.testBit u = true → extra u < nV)
    (hDom : ∀ u < nV, isDefMask.testBit u = true → dom.testBit (u * nV + extra u) = true)
    (hkv : mask.testBit (extra v) = true) :
    ∀ u < nV, isDefMask.testBit u = true → (restrictDom dom v mask).testBit (u * nV + extra u) = true := by
  intro u hu hdu
  rw [testBit_restrictDom dom v mask u (extra u) (hExLt u hu hdu)]
  by_cases huv : u = v
  · rw [ite_eq_left_iff.mpr (fun h => absurd huv h), hDom u hu hdu, huv, hkv]; rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h huv)]; exact hDom u hu hdu

theorem sound {M : List (List ℕ)} {extra : Nat → Nat}
    (hBase : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [])
    (hExM : ∀ v < nV, isDefMask.testBit v = true → extra v < nV ∧ extra v ∈ M.getD v [])
    (dom : Nat) (tr : PTree)
    (hDom : ∀ v < nV, isDefMask.testBit v = true → dom.testBit (v * nV + extra v) = true)
    (hc : check dom tr = true) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hExLt : ∀ u < nV, isDefMask.testBit u = true → extra u < nV :=
    fun u hu hd => (hExM u hu hd).1
  induction tr generalizing dom with
  | win a b =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcb⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hca⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hdisj⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨has, hbt⟩
    exact win_of_steps has hbt (beq_iff_eq.mp hdisj)
      (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hca u hu))
      (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hcb u hu))
  | abs v =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hzero⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have h1 : (getDom dom v).testBit (extra v) = true := by
      rw [testBit_getDom dom v (extra v) (hExLt v hv' hdef)]; exact hDom v hv' hdef
    rw [beq_iff_eq.mp hzero, Nat.zero_testBit] at h1
    exact absurd h1 Bool.false_ne_true
  | shr v a b k ih =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hbranch⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hdisj⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hbt⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, has⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have hdisj' := beq_iff_eq.mp hdisj
    obtain ⟨hexlt, hexM⟩ := hExM v hv' hdef
    cases hav : a.testBit v
    · rw [hav] at hbranch
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hck⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hceb⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨_, hca⟩
      cases hbx : b.testBit (extra v)
      · apply ih (restrictDom dom v (allMask ^^^ (b &&& allMask))) _ hck
        exact dom_restrict_sub hExLt hDom (by
          rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hbx]; rfl)
      · refine win_of_steps has hbt hdisj'
          (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hca u hu)) ?_
        intro u hu hxu
        by_cases huv : u = v
        · rw [huv]; exact ⟨extra v, hexlt, hexM, hbx⟩
        · rcases Bool.or_eq_true_iff.mp (allBelow_true hceb u hu) with heq | hcu
          · exact absurd (beq_iff_eq.mp heq) huv
          · exact step_of_closedU hBase hExM hDom hu hxu hcu
    · rw [hav] at hbranch
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hck⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hcea, hcb⟩
      cases hax : a.testBit (extra v)
      · apply ih (restrictDom dom v (allMask ^^^ (a &&& allMask))) _ hck
        exact dom_restrict_sub hExLt hDom (by
          rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hax]; rfl)
      · refine win_of_steps has hbt hdisj' ?_
          (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hcb u hu))
        intro u hu hxu
        by_cases huv : u = v
        · rw [huv]; exact ⟨extra v, hexlt, hexM, hax⟩
        · rcases Bool.or_eq_true_iff.mp (allBelow_true hcea u hu) with heq | hcu
          · exact absurd (beq_iff_eq.mp heq) huv
          · exact step_of_closedU hBase hExM hDom hu hxu hcu
  | spl v m l r ihl ihr =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcr⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcl⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have hexlt := hExLt v hv' hdef
    cases hmx : m.testBit (extra v)
    · apply ihr (restrictDom dom v (allMask ^^^ (m &&& allMask))) _ hcr
      exact dom_restrict_sub hExLt hDom (by
        rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hmx]; rfl)
    · apply ihl (restrictDom dom v (m &&& allMask)) _ hcl
      exact dom_restrict_sub hExLt hDom (by
        rw [Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hmx]; rfl)

theorem main (M : List (List ℕ)) (_hLen : M.length = nV)
    (hM : ∀ v : ℕ, v < nV →
      (∀ w ∈ N_adj.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < nV ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hBaseM : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [] := by
    intro u hu w hw hbw
    have h1 := allBelow_true (allBelow_true hCheckParts.2.2.2.1 u hu) w hw
    rw [hbw, Bool.not_true, Bool.false_or] at h1
    exact (hM u hu).1 w (List.mem_of_elem_eq_true h1)
  have hEx : ∀ v < nV, isDefMask.testBit v = true →
      ∃ w, w < nV ∧ w ∈ M.getD v [] ∧ initDom.testBit (v * nV + w) = true := by
    intro v hv hdef
    have hlen : (N_adj.getD v []).length < 3 := by
      have h1 := allBelow_true hCheckParts.2.2.2.2.1 v hv
      rw [hdef, Bool.not_true, Bool.false_or] at h1
      exact of_decide_eq_true h1
    have hcard : (N_adj.getD v []).toFinset.card < 3 :=
      Nat.lt_of_le_of_lt (List.toFinset_card_le _) hlen
    have hnot : ¬ ((M.getD v []).toFinset ⊆ (N_adj.getD v []).toFinset) := by
      intro hsub
      exact Nat.not_lt.mpr (Nat.le_trans (hM v hv).2.2 (Finset.card_le_card hsub)) hcard
    have hexw : ∃ w, w ∈ (M.getD v []).toFinset ∧ w ∉ (N_adj.getD v []).toFinset := by
      by_contra hall
      apply hnot
      intro w hw
      by_contra hnw
      exact hall ⟨w, hw, hnw⟩
    obtain ⟨w, hwM, hwN⟩ := hexw
    rw [List.mem_toFinset] at hwM hwN
    obtain ⟨hwlt, hwne⟩ := (hM v hv).2.1 w hwM
    have hi := allBelow_true hCheckParts.2.2.2.2.2.1 v hv
    rw [hdef, Bool.not_true, Bool.false_or] at hi
    have hi2 := allBelow_true hi w hwlt
    have hne_b : (w == v) = false := beq_false_of_ne hwne
    have hel_b : (N_adj.getD v []).elem w = false := by
      cases hel : (N_adj.getD v []).elem w
      · rfl
      · exact absurd (List.mem_of_elem_eq_true hel) hwN
    rw [hne_b, hel_b, Bool.false_or, Bool.false_or, testBit_getDom initDom v w hwlt] at hi2
    exact ⟨w, hwlt, hwM, hi2⟩
  let extra : Nat → Nat := fun v =>
    if h : v < nV ∧ isDefMask.testBit v = true then Classical.choose (hEx v h.1 h.2) else 0
  have hExSpec : ∀ v < nV, isDefMask.testBit v = true →
      extra v < nV ∧ extra v ∈ M.getD v [] ∧ initDom.testBit (v * nV + extra v) = true := by
    intro v hv hdef
    have hsp := Classical.choose_spec (hEx v hv hdef)
    have heq : extra v = Classical.choose (hEx v hv hdef) := by
      dsimp only [extra]; split
      · rfl
      · exact absurd (And.intro hv hdef) ‹_›
    rw [heq]; exact hsp
  exact sound hBaseM (fun v hv hd => ⟨(hExSpec v hv hd).1, (hExSpec v hv hd).2.1⟩)
    initDom proofTree (fun v hv hd => (hExSpec v hv hd).2.2) hCheckParts.2.2.2.2.2.2

end PEqualNP.Outside.L_lib_31081

theorem PEqualNP.Outside.L_lib_31081 :
    let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [0, 35], [0, 1]]
    ∀ M : List (List ℕ), M.length = 36 →
      (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro _ M hLen hM
  exact PEqualNP.Outside.L_lib_31081.main M hLen hM
