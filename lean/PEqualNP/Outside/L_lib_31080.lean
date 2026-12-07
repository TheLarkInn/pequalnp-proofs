import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_31080

abbrev N_adj : List (List ℕ) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [0, 35], [0, 1]]

def nV : Nat := 36
def sV : Nat := 0
def tV : Nat := 8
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
  (.shr 1 3 68719476732 (.shr 3 13 68719476722 (.shr 5 53 68719476682 (.shr 6 22906491989 45812984746 
  (.shr 7 213 68719476522 (.shr 9 68719475883 852 (.shr 11 68719473323 3412 (.shr 13 68719463083 13652 
  (.shr 15 68719422123 54612 (.shr 17 68719258283 218452 (.shr 19 68718602923 873812 (.shr 21 68715981483 3495252 
  (.shr 23 68705495723 13981012 (.shr 25 68663552683 55924052 (.shr 27 68495780523 223696212 (.shr 29 67824691883 894784852 
  (.shr 31 65140337323 3579139412 (.shr 33 54402919083 14316557652 (.shr 34 11453246123 22906492244 
  (.shr 34 45812984427 22906492288 (.shr 35 11453246123 57266230612 (.shr 1 22906491907 45812984744 
  (.shr 3 22906491917 45812984818 (.shr 5 22906491957 45812984778 (.shr 6 22906491991 45812984744 
  (.shr 6 34359738453 28633115562 (.shr 7 22906492117 45812984618 (.shr 14 45812983979 22356 (.shr 16 45812983979 87892 
  (.shr 30 45812983979 1431656276 (.shr 34 45812983979 22906492756 (.spl 31 715827840 (.shr 6 65856164991 2863311744 
  (.shr 31 2863311445 57266230698 (.shr 32 28633115221 40086361514 (.shr 34 2863311573 31496426752 
  (.shr 34 45812984405 22906492330 (.shr 7 42949673215 24338148608 (.shr 9 42949673727 24338148608 
  (.shr 30 7158278741 61561197994 (.shr 5 2863311061 65856165674 (.shr 9 22906491605 45812985130 
  (.shr 30 2863309525 1431657728 (.shr 34 2863309525 31496428800 (.shr 5 65856166975 2863309696 (.shr 11 42949675775 24338150656 
  (.shr 11 22906489557 45812987178 (.shr 30 2863303381 1431663872 (.shr 34 2863303381 31496434944 
  (.shr 5 65856172095 2863304064 (.shr 13 42949683967 24338158848 (.shr 13 22906481365 45812995370 
  (.shr 30 2863278805 1431688448 (.shr 34 2863278805 31496459520 (.shr 5 65856192575 2863281536 (.shr 15 42949716735 24338191616 
  (.shr 15 22906448597 45813028138 (.shr 30 2863180501 1431786752 (.shr 34 2863180501 31496557824 
  (.shr 5 65856274495 2863191424 (.shr 17 42949847807 24338322688 (.shr 17 22906317525 45813159210 
  (.shr 30 2862787285 1432179968 (.shr 34 2862787285 31496951040 (.shr 5 65856602175 2862830976 (.shr 19 42950372095 24338846976 
  (.shr 19 22905793237 45813683498 (.shr 30 2861214421 1433752832 (.shr 34 2861214421 31498523904 
  (.shr 5 65857912895 2861389184 (.shr 21 42952469247 24340944128 (.shr 21 22903696085 45815780650 
  (.shr 30 2854922965 1440044288 (.shr 34 2854922965 31504815360 (.shr 5 65863155775 2855622016 (.shr 23 42960857855 24349332736 
  (.shr 23 22895307477 45824169258 (.shr 30 2829757141 1465210112 (.shr 34 2829757141 31529981184 
  (.shr 5 65884127295 2832553344 (.shr 25 42994412287 24382887168 (.shr 25 22861753045 45857723690 
  (.shr 30 2729093845 1565873408 (.shr 34 2729093845 31630644480 (.shr 5 65968013375 2740278656 (.shr 27 43128630015 24517104896 
  (.shr 27 22727535317 45991941418 (.shr 34 2326440661 32033297664 (.shr 5 36238786623 28140983552 
  (.shr 29 43665500927 25053975808 (.win 22190664405 46528812330))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 
  (.spl 34 11453245440 (.shr 6 127 34359738240 (.shr 32 28633115221 40086361514 (.shr 33 11453246037 57266230698 
  (.shr 7 34359738623 28633115904 (.shr 35 11453245611 57266231124 (.shr 5 34359738431 28633115904 
  (.spl 5 8589934848 (.shr 9 22906491605 45812985130 (.shr 7 22906494165 45812982570 (.shr 11 22906489557 45812987178 
  (.shr 7 22906499285 45812976938 (.shr 13 22906481365 45812995370 (.shr 7 22906519765 45812954410 
  (.shr 15 22906448597 45813028138 (.shr 7 22906601685 45812864298 (.shr 17 22906317525 45813159210 
  (.shr 7 22906929365 45812503850 (.shr 19 22905793237 45813683498 (.shr 7 22908240085 45811062058 
  (.shr 21 22903696085 45815780650 (.shr 7 22913482965 45805294890 (.shr 23 22895307477 45824169258 
  (.shr 7 22934454485 45782226218 (.shr 25 22861753045 45857723690 (.shr 7 23018340565 45689951530 
  (.shr 27 22727535317 45991941418 (.shr 29 22190664405 46528812330 (.shr 7 23353884885 45320852778 
  (.shr 7 24696062165 43844457770 (.shr 34 42949673215 24338148608 (.shr 31 37223049983 31496426752 (.win 20043180757 48676295978))))))))))))))))))))))))) 
  (.shr 33 54402918955 14316557780 (.shr 35 11453245995 57266230740 (.spl 6 2863311360 (.shr 30 7158278741 61561197994 
  (.shr 31 54402918997 14316557738 (.shr 34 37223049983 31496426752 (.shr 9 42949673727 24338148608 
  (.shr 3 42949672975 24338148608 (.spl 5 2863267840 (.shr 11 22906489557 45812987178 (.shr 9 22906499797 45812976938 
  (.shr 13 22906481365 45812995370 (.shr 9 22906520277 45812954410 (.shr 15 22906448597 45813028138 
  (.shr 6 65856207957 2863268650 (.shr 6 22906601557 45812864426 (.shr 15 28633072213 34359803306 
  (.shr 15 65856121557 2863355178 (.shr 17 24338016853 42949891498 (.shr 30 2863180459 1431786836 
  (.shr 30 2863267883 1431699412 (.shr 34 2863180459 31496557908 (.shr 34 2863267883 31496470484 
  (.shr 35 2863180459 65856296276 (.shr 35 2863267883 65856208852 (.shr 1 22906601475 45812864424 
  (.shr 3 22906622989 45812853746 (.shr 5 22906623029 45812853706 (.shr 17 22906317525 45813159210 
  (.shr 6 65856602197 2862831018 (.shr 19 24337623637 42950546858 (.shr 30 2862787243 1432180052 
  (.shr 34 2862787243 31496951124 (.shr 35 2862787243 65856689492 (.shr 1 22906929155 45812503976 
  (.shr 3 22907016205 45812460530 (.shr 5 22907016245 45812460490 (.shr 19 22905793237 45813683498 
  (.shr 6 65857912917 2861389226 (.shr 21 24336050773 42953168298 (.shr 30 2861214379 1433752916 
  (.shr 34 2861214379 31498523988 (.shr 35 2861214379 65858262356 (.shr 1 22908239875 45811062184 
  (.shr 3 22908589069 45810887666 (.shr 5 22908589109 45810887626 (.shr 21 22903696085 45815780650 
  (.shr 6 65863155797 2855622058 (.shr 23 24329759317 42963654058 (.shr 30 2854922923 1440044372 
  (.shr 34 2854922923 31504815444 (.shr 35 2854922923 65864553812 (.shr 1 22913482755 45805295016 
  (.shr 3 22914880525 45804596210 (.shr 5 22914880565 45804596170 (.shr 23 22895307477 45824169258 
  (.shr 6 65884127317 2832553386 (.shr 25 24304593493 43005597098 (.shr 30 2829757099 1465210196 
  (.shr 34 2829757099 31529981268 (.shr 35 2829757099 65889719636 (.shr 1 22934454275 45782226344 
  (.shr 3 22940046349 45779430386 (.shr 5 22940046389 45779430346 (.shr 25 22861753045 45857723690 
  (.shr 6 65968013397 2740278698 (.shr 27 24203930197 43173369258 (.shr 30 2729093803 1565873492 
  (.shr 35 2729093803 65990382932 (.shr 1 23018340355 45689951656 (.shr 3 23040709645 45678767090 
  (.shr 5 23040709685 45678767050 (.shr 27 22727535317 45991941418 (.shr 6 66303557717 2371179946 
  (.shr 29 23801277013 43844457898 (.shr 5 22190664405 46528812330 (.shr 34 36238786623 28140983552 (.win 2326440703 32033297664))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 
  (.spl 34 2863267840 (.shr 15 42949716735 24338191616 (.shr 17 25769585205 218560 (.shr 19 68718602795 873940 
  (.shr 21 68715981355 3495380 (.shr 23 68705495595 13981140 (.shr 25 68663552555 55924180 (.shr 27 68495780395 223696340 
  (.spl 17 42949716523 (.shr 34 42949847807 24338322688 (.shr 15 2863180459 31496557908 (.shr 1 22906448429 45813028306 
  (.shr 3 22906448437 45813028298 (.shr 6 45812809855 22906623232 (.shr 6 65856121429 2863355306 
  (.shr 17 22906448397 218608 (.shr 17 22906448419 218588 (.shr 17 174677 57266230698 (.shr 17 64424640597 3579161386 
  (.shr 31 131159 4294836136 (.shr 35 2863311523 65856165212 (.shr 35 22906448597 45813028096 (.win 131167 68719345568)))))))))))))) 
  (.spl 19 42949847595 (.shr 34 42950372095 24338846976 (.shr 6 45812285567 22906885376 (.shr 19 64425208405 3579139498 
  (.shr 6 68718602837 873898 (.shr 17 65856602197 2862831018 (.shr 35 524395 68718952320 (.shr 1 22906317443 45813159272 
  (.shr 1 22906317357 45813159378 (.shr 19 22905749597 45813705506 (.shr 3 68718602893 873826 (.win 22906317493 45813159242))))))))))) 
  (.spl 1 336 (.shr 31 2863311533 65856165202 (.shr 19 65855466157 2864010578 (.shr 6 65857912917 2861389226 
  (.shr 21 28631018069 34363233706 (.shr 21 65853369005 2866107730 (.shr 6 65863155797 2855622058 
  (.shr 23 28624726613 34373719466 (.shr 23 65844980397 2874496338 (.shr 6 65884127317 2832553386 
  (.shr 25 28599560789 34415662506 (.shr 25 65811425965 2908050770 (.shr 6 65968013397 2740278698 
  (.shr 27 28498897493 34583434666 (.shr 27 65677208237 3042268498 (.shr 6 66303557717 2371179946 
  (.shr 29 23801277013 43844457898 (.win 22190664365 46528812370))))))))))))))))) 
  (.spl 3 320 (.shr 31 2863311541 65856165194 (.shr 19 65855466165 2864010570 (.shr 6 65857912917 2861389226 
  (.shr 21 28631018069 34363233706 (.shr 21 65853369013 2866107722 (.shr 6 65863155797 2855622058 
  (.shr 23 28624726613 34373719466 (.shr 23 65844980405 2874496330 (.shr 6 65884127317 2832553386 
  (.shr 25 28599560789 34415662506 (.shr 25 65811425973 2908050762 (.shr 6 65968013397 2740278698 
  (.shr 27 28498897493 34583434666 (.shr 27 65677208245 3042268490 (.shr 6 66303557717 2371179946 
  (.shr 29 23801277013 43844457898 (.win 22190664373 46528812362))))))))))))))))) 
  (.spl 21 42950371883 (.shr 34 42952469247 24340944128 (.shr 6 45810188415 22907933952 (.shr 21 65853368917 2866107818 
  (.shr 6 68715981397 3495338 (.shr 19 65857912917 2861389226 (.shr 35 22905793237 45813683456 (.shr 35 2097259 68717379456 
  (.shr 1 22905793155 45813683560 (.shr 1 22905793237 45813683458 (.shr 31 2863311501 65856165234 
  (.shr 35 2863311523 65856165212 (.shr 31 2863308895 65856167840 (.shr 3 65855466127 2864010592 (.win 22905793269 45813683466)))))))))))))) 
  (.spl 23 42952469035 (.shr 34 42960857855 24349332736 (.shr 6 45801799807 22912128256 (.shr 23 65844980309 2874496426 
  (.shr 6 68705495637 13981098 (.shr 21 65863155797 2855622058 (.shr 35 22903696085 45815780608 (.shr 35 8388715 68711088000 
  (.shr 1 22903696003 45815780712 (.shr 1 22903696085 45815780610 (.shr 31 2863311501 65856165234 
  (.shr 35 2863311523 65856165212 (.shr 31 2863308895 65856167840 (.shr 3 65853368975 2866107744 (.win 22903696117 45815780618)))))))))))))) 
  (.spl 34 2147483648 (.shr 29 43665500927 25053975808 (.shr 6 65140337237 3579139498 (.shr 3 22190664373 46528812362 
  (.shr 1 22190664245 46528812482 (.shr 1 22190664333 46528812402 (.shr 3 22190664245 46528812490 
  (.shr 31 22190664205 3579139568 (.shr 35 2863308895 65856167840 (.shr 31 22190664195 3579139580 
  (.shr 35 2863311523 65856165212 (.shr 35 22190664405 46528812288 (.win 2147483775 66571992960)))))))))))) 
  (.shr 6 45097156735 23264449792 (.shr 28 1789569621 66929907114 (.shr 29 65140337237 3579139498 
  (.shr 15 45097200383 23264449792 (.spl 15 715653120 (.shr 6 22906601557 45812864426 (.shr 28 2863180459 358045012 
  (.shr 34 2863180459 31496557908 (.shr 35 2863180459 65856296276 (.shr 1 22906622979 45812853544 
  (.spl 34 536870912 (.shr 27 43128630015 24517104896 (.shr 27 2326440703 32033297664 (.shr 6 65677208149 3042268586 
  (.shr 1 22727535157 45991941570 (.shr 29 67824691747 894784988 (.shr 3 22727535157 45991941578 
  (.shr 29 67824691723 894785012 (.shr 31 536871003 3758096288 (.shr 35 2863308895 65856167840 (.shr 31 536870999 3758096296 
  (.shr 35 2863311523 65856165212 (.shr 35 22727535317 45991941376 (.win 536871039 68182605696))))))))))))) 
  (.shr 6 45634027647 22996145408 (.shr 27 28096244309 35254523306 (.shr 27 65677208149 3042268586 
  (.shr 15 45634071295 22996145408 (.shr 17 45634202367 22996145408 (.shr 26 447261269 68272215466 
  (.spl 6 524288 (.shr 25 28498897493 34583434666 (.shr 23 65844980309 2874496426 (.shr 25 65811425877 2908050858 (.win 28599560789 34415662506)))) 
  (.shr 19 23084575317 45634901418 (.spl 17 178257920 (.shr 26 2862787243 90002772 (.shr 34 2862787243 31496951124 
  (.shr 35 2862787243 65856689492 (.shr 1 22907016195 45812460328 (.spl 6 2097152 (.shr 25 28498897493 34583434666 
  (.shr 23 65844980309 2874496426 (.shr 25 65811425877 2908050858 (.win 28599560789 34415662506)))) 
  (.shr 21 23081953877 45637522858 (.spl 19 176160768 (.shr 26 2861214379 91575636 (.shr 34 2861214379 31498523988 
  (.shr 35 2861214379 65858262356 (.shr 1 22908589059 45810887464 (.spl 6 8388608 (.shr 25 28498897493 34583434666 
  (.shr 23 65844980309 2874496426 (.shr 25 65811425877 2908050858 (.win 28599560789 34415662506)))) 
  (.shr 23 23071468117 45648008618 (.spl 21 167772160 (.shr 26 2854922923 97867092 (.shr 34 2854922923 31504815444 
  (.shr 35 2854922923 65864553812 (.shr 1 22914880515 45804596008 (.spl 23 134217728 (.shr 6 65884127317 2832553386 
  (.shr 25 24304593493 43005597098 (.shr 34 2829757099 31529981268 (.shr 25 2729093803 31630644564 
  (.shr 6 65811425877 2908050858 (.shr 26 23264362581 45186678698 (.shr 1 34477178883 28602356992 
  (.shr 1 22861752885 45857723842 (.shr 27 22727491677 45991963426 (.shr 3 22861752885 45857723850 
  (.shr 27 68495780363 223696372 (.shr 31 134217819 4160749472 (.shr 35 2863308895 65856167840 (.shr 31 134217815 4160749480 
  (.shr 35 2863311523 65856165212 (.shr 35 22861753045 45857723648 (.win 134217855 68585258880))))))))))))))))) 
  (.shr 6 65844980309 2874496426 (.shr 1 22895307317 45824169410 (.shr 27 22727491677 45991963426 
  (.shr 3 22895307317 45824169418 (.shr 25 68663552523 55924212 (.shr 27 68495780363 223696372 (.shr 31 167772251 4127195040 
  (.shr 35 2863308895 65856167840 (.shr 31 167772247 4127195048 (.shr 35 2863311523 65856165212 (.shr 35 22895307477 45824169216 
  (.shr 6 134217855 68585258880 (.shr 25 28498897493 34583434666 (.shr 25 22861709405 45857745698 
  (.shr 25 64469205077 3579161386 (.win 33554559 68685922176))))))))))))))))))))) (.shr 6 65853368917 2866107818 
  (.shr 35 22903696085 45815780608 (.shr 3 22903696117 45815780618 (.shr 31 65853368975 2866107744 
  (.shr 35 2863308895 65856167840 (.shr 1 22903695925 45815780802 (.shr 27 22727491677 45991963426 (.win 167772279 68551704456))))))))))))))) 
  (.shr 3 22905793269 45813683466 (.shr 1 22905793077 45813683650 (.shr 25 68663552547 55924188 (.shr 27 68495780387 223696348 
  (.shr 1 22905793165 45813683570 (.shr 35 22905793155 45813683560 (.shr 6 167772279 68551704456 
  (.shr 25 28498897493 34583434666 (.shr 23 65844980309 2874496426 (.shr 25 65811425877 2908050858 (.win 28599560789 34415662506)))))))))))))))))) 
  (.shr 1 22906317365 45813159362 (.shr 3 22906317525 45813159178 (.shr 25 68663552547 55924188 (.shr 27 68495780387 223696348 
  (.shr 1 22906317453 45813159282 (.shr 35 22906317443 45813159272 (.shr 6 167772279 68551704456 
  (.shr 25 28498897493 34583434666 (.shr 23 65844980309 2874496426 (.shr 25 65811425877 2908050858 (.win 28599560789 34415662506)))))))))))))))))))))))))) 
  (.shr 1 22906448437 45813028290 (.shr 3 22906448437 45813028298 (.shr 6 65856121429 2863355306 
  (.shr 29 715871325 57266187042 (.shr 35 22906448597 45813028096 (.shr 25 68663552523 55924212 (.shr 27 68495780363 223696372 
  (.shr 29 67824691723 894785012 (.win 715784279 57266187048)))))))))))))))))))))))))))) (.shr 6 45812940927 22906514688 
  (.shr 15 65856121429 2863355306 (.shr 18 22906841685 45812635050 (.shr 19 64425208405 3579139498 
  (.shr 20 22907890261 45811586474 (.shr 22 22912084565 45807392170 (.shr 23 65844980309 2874496426 
  (.shr 24 22928861781 45790614954 (.shr 25 65811425877 2908050858 (.shr 26 22995970645 45723506090 
  (.shr 27 65677208149 3042268586 (.shr 28 1789569621 66929907114 (.shr 29 65140337237 3579139498 
  (.shr 27 28096244309 35254523306 (.shr 25 28498897493 34583434666 (.shr 23 28599560789 34415662506 
  (.shr 21 68705495637 13981098 (.shr 19 23081953877 45637522858 (.shr 19 28631018069 34363233706 
  (.shr 17 68718602837 873898 (.shr 15 28632984149 34359956906 (.shr 7 45812941055 22906514688 (.shr 9 45812941567 22906514688 
  (.shr 16 447392341 68182693290 (.shr 16 22660426325 46036768170 (.shr 16 22844975701 45868996010 
  (.shr 16 22891113045 45827052970 (.shr 16 22902647381 45816567210 (.shr 16 22905530965 45813945770 
  (.shr 14 109141 68719367594 (.spl 9 22906490880 (.shr 5 22906491605 45812985130 (.shr 1 22906491523 45812985192 
  (.shr 3 22906491637 45812985098 (.shr 1 22906491437 45812985298 (.shr 3 22906491533 45812985186 
  (.shr 31 2863311541 65856165194 (.shr 17 22906317493 45813159242 (.shr 15 65856295605 2863181130 (.win 65856645813 2862830922))))))))) 
  (.shr 14 2862785195 23892 (.shr 16 2862654123 89428 (.shr 6 65856166997 2863309738 (.shr 35 2863309483 65856167252 
  (.shr 1 22906493955 45812982696 (.shr 3 22906493965 45812982770 (.shr 5 22906494005 45812982730 
  (.shr 7 22906494165 45812982570 (.shr 11 107093 68719349162 (.shr 34 41131 34359697236 (.shr 11 34359741183 28633117952 
  (.spl 17 128 (.shr 15 2863180395 218496 (.shr 5 41173 68719435562 (.shr 11 22906489557 45812987178 
  (.shr 16 2862647979 95572 (.shr 5 68719439935 36224 (.shr 13 22906481365 45812995370 (.shr 6 68719422079 54656 (.win 98389 68719361962)))))))) 
  (.spl 15 128 (.shr 5 41173 68719435562 (.shr 11 22906489557 45812987178 (.shr 16 2862647979 95572 
  (.shr 5 68719439935 36224 (.shr 13 22906481365 45812995370 (.shr 6 68719422079 54656 (.win 98389 68719361962))))))) 
  (.spl 1 336 (.shr 31 2863311533 65856165202 (.shr 15 22906448429 45813028306 (.shr 17 22906317357 45813159378 
  (.shr 11 65856293549 2863183186 (.shr 13 65856285357 2863191378 (.shr 13 65856613037 2862830930 
  (.shr 16 2862647979 95572 (.shr 5 22906522325 45812954410 (.win 100909 2862626130))))))))) 
  (.spl 13 22906473089 (.shr 1 22906481365 45812995330 (.shr 3 22906481333 45812995402 (.shr 15 22906481293 54640 
  (.shr 15 22906481315 54620 (.shr 31 41559 4294925736 (.shr 35 2863311523 65856165212 (.shr 35 22906481365 45812995328 
  (.shr 35 41563 68719435168 (.shr 11 22906489599 45812987136 (.win 35583 68719441152)))))))))) (.shr 6 22906522197 45812954538 
  (.shr 11 24661 68719447978 (.shr 5 22906489557 45812987178 (.shr 35 22906489599 45812987136 (.shr 13 13399 57266228008 
  (.shr 13 68719424597 52010 (.shr 15 46295 57266228008 (.shr 1 22906448429 45813028306 (.shr 1 68719462915 13736 
  (.shr 3 22906489485 45812987234 (.shr 3 22906489557 45812987146 (.shr 31 2863311541 65856165194 
  (.shr 15 22906448437 45813028298 (.win 65856293557 2863183178))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 
  (.shr 31 25769803861 38654705578 (.shr 35 8589934699 60129542016 (.shr 1 20043180675 48676296040 
  (.shr 1 20043180589 48676296146 (.shr 3 20043180685 48676296034 (.win 20043180725 48676296010)))))))))))))))) 
  (.shr 6 45812984405 22906492330 (.shr 35 127 68719476608 (.shr 1 125 68719476610 (.shr 5 45812984533 22906492202 
  (.shr 7 22906492119 45812984616 (.shr 13 109 16256 (.shr 15 109 65408 (.shr 17 109 262016 (.shr 25 109 67108736 
  (.shr 27 109 268435328 (.spl 13 22906470401 (.shr 3 22906481333 45812995402 (.win 22906481293 45812995442)) 
  (.spl 9 22906490881 (.shr 5 22906491605 45812985130 (.shr 3 22906491637 45812985098 (.shr 1 22906491437 45812985298 
  (.shr 3 22906491533 45812985186 (.shr 13 22906481333 45812995402 (.win 22906491445 45812952394)))))) 
  (.spl 5 11453245952 (.spl 5 11453235200 (.shr 13 22906481367 45812995368 (.spl 17 22906142721 (.shr 3 22906317493 45813159242 (.win 22906317453 45813159282)) 
  (.spl 15 22906404865 (.shr 5 22906448597 45813028138 (.shr 1 22906448429 45813028306 (.shr 3 22906448437 45813028298 
  (.shr 17 22906448419 218588 (.shr 6 117 68719476618 (.win 93 45812471074)))))) 
  (.spl 5 11453202432 (.shr 15 22906448599 45813028136 (.spl 5 11452547072 (.shr 19 22905793239 45813683496 
  (.shr 19 34360437461 28633814314 (.spl 23 22884122625 (.shr 5 22895307477 45824169258 (.shr 3 22895307317 45824169418 
  (.shr 6 117 68719476618 (.shr 1 22906470493 45812995362 (.shr 31 20043180589 48676296146 (.shr 19 25770502829 38654006610 
  (.shr 3 22908589069 45810887666 (.shr 5 22908589109 45810887626 (.shr 21 25766308365 3495408 (.shr 21 22903696085 45815780650 
  (.shr 3 22914880565 45804596170 (.shr 21 22914880525 45804596210 (.win 2796205 57266230610))))))))))))) 
  (.spl 1 80 (.shr 31 2863311533 65856165202 (.shr 29 22190664365 46528812370 (.shr 5 24696061997 43844457810 
  (.shr 21 2796205 57266230610 (.shr 19 699053 57266230610 (.shr 3 22908589069 45810887666 (.shr 5 22908589109 45810887626 
  (.shr 21 22903696085 45815780650 (.shr 3 22914880525 45804596210 (.shr 5 22914880565 45804596170 
  (.shr 19 22914181845 45805294890 (.shr 19 24696761005 43844457810 (.shr 23 11184813 57266230610 
  (.shr 3 22940046349 45779430386 (.shr 5 22940046389 45779430346 (.shr 19 22935153365 45782226218 
  (.shr 25 22861753045 45857723690 (.shr 25 44739245 57266230610 (.shr 3 23040709645 45678767090 
  (.shr 5 23040709685 45678767050 (.shr 19 23019039445 45689951530 (.shr 27 22727535317 45991941418 
  (.shr 27 178956973 57266230610 (.shr 5 23353884717 45320852818 (.shr 19 23354583765 45320852778 
  (.shr 31 20043180757 48676295978 (.win 25770502829 38654006610))))))))))))))))))))))))))) (.shr 6 22906470493 45812995362 
  (.shr 3 117 68719476618 (.shr 29 22190664373 46528812362 (.shr 31 20043180725 48676296010 (.shr 5 24696062005 43844457802 
  (.shr 5 30064771125 37938877770 (.shr 19 28632416309 34360786890 (.shr 19 699061 57266230602 (.shr 5 22908589109 45810887626 
  (.shr 21 22903696085 45815780650 (.shr 19 30065470133 37938877770 (.shr 21 25766308387 3495388 
  (.shr 21 2796213 57266230602 (.shr 5 22914880565 45804596170 (.shr 23 68705495587 13981148 (.shr 23 11184821 57266230602 
  (.shr 5 22940046389 45779430346 (.shr 25 68663552547 55924188 (.shr 25 22861753047 45857723688 
  (.shr 25 44739253 57266230602 (.shr 5 23040709685 45678767050 (.shr 27 68495780387 223696348 (.shr 27 22727535319 45991941416 
  (.shr 27 24875018965 43844457770 (.shr 31 65677208245 3042268490 (.shr 25 28454158389 34426847178 
  (.shr 27 31317469911 37402006824 (.shr 27 178956981 57266230602 (.win 33867606709 34583434570))))))))))))))))))))))))))))))))) 
  (.shr 15 45812329173 22906885418 (.spl 6 32 (.shr 3 117 68719476618 (.shr 17 22906317493 45813159242 
  (.shr 15 43701 57266230602 (.shr 5 22906623029 45812853706 (.win 22907016245 45812460490))))) (.shr 1 22906470493 45812995362 
  (.shr 15 43693 57266230610 (.shr 17 174765 57266230610 (.shr 5 22906972885 45812503850 (.shr 3 22907016205 45812460530 (.win 22907016245 45812460490)))))))))) 
  (.shr 13 22906612437 45812864298 (.shr 13 22907005653 45812471082 (.shr 13 45812296405 22906852650 
  (.shr 1 10925 68719465810 (.shr 6 22906470493 45812995362 (.shr 3 117 68719476618 (.shr 13 22906481333 45812995402 (.win 34359705655 16328)))))))))))) 
  (.shr 7 45812941013 22906514218 (.spl 3 42949673282 (.shr 15 22906448437 45813028298 (.shr 17 22906317493 45813159242 
  (.shr 29 22190664373 46528812362 (.shr 27 22727535157 45991941578 (.shr 25 22861752885 45857723850 
  (.shr 23 22895307317 45824169418 (.shr 9 24696062645 43844457802 (.shr 13 24696072885 43844457802 
  (.shr 15 24696105653 43844457802 (.shr 17 24696236725 43844457802 (.shr 23 24707246773 43844457802 
  (.shr 5 22906494005 45812982730 (.shr 7 22906494165 45812982570 (.shr 11 25054005941 43665470794 
  (.shr 11 25054087861 43665380682 (.shr 11 25054415541 43665020234 (.shr 11 25081940661 43634742602 
  (.shr 11 23018343093 45689951562 (.shr 11 23353887413 45320852810 (.shr 23 23029525173 45689951562 
  (.shr 23 23365069493 45320852810 (.shr 7 25759314101 42960162122 (.shr 1 173 57266230610 (.win 221 68719476514)))))))))))))))))))))))) 
  (.shr 6 117 68719476618 (.shr 1 93 68719476642 (.shr 29 22190664365 46528812370 (.shr 7 173 57266230610 
  (.shr 9 685 57266230610 (.shr 11 24696064685 43844457810 (.shr 3 22906493965 45812982770 (.shr 5 22906494005 45812982730 
  (.shr 7 22906494165 45812982570 (.shr 5 45812981973 22906494762 (.shr 11 22906522325 45812954410 (.win 25054011565 43665461074))))))))))))))) 
  (.shr 33 11453246167 57266230568 (.shr 1 11453246125 57266230610 (.shr 6 22906470493 45812995362 
  (.shr 3 117 68719476618 (.shr 33 34359738421 17179869130 (.win 11453246133 57266230602))))))))))))))))))))))))))))))))))))))))))))))))))))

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

end PEqualNP.Outside.L_lib_31080

theorem PEqualNP.Outside.L_lib_31080 :
    let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [0, 35], [0, 1]]
    ∀ M : List (List ℕ), M.length = 36 →
      (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro _ M hLen hM
  exact PEqualNP.Outside.L_lib_31080.main M hLen hM
