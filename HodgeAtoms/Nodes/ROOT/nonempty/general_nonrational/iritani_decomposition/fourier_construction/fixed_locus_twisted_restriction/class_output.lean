module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_output.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin_loop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_biproduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pieces_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_normalization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory MarkedCurveSections

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z




open DerivedCategory TauCeti.SheafOfModules HodgeAtoms.BigJAssembly
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Rk(" hQ "," x "," M ")" => bigJFixed_point_rank hQ x M
open scoped ZeroObject

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) {Y : SmoothProjectiveComplexVariety}
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
    (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj (complexDual K))
    {n k : ℕ} (m : Fin ((n+1)+1) → ℕ) (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ j : Fin (n+1), Fin (m j.succ))
    (c : Fin k → Fin ((n+1)+1)) (a : ∀ j, Fin (m (c j)))
    {W : Fin ((n+1)+1) → SmoothProjectiveComplexVariety} (f : ∀ i, (W i).over ⟶ Y.over)
    (β : ∀ i, H₂(W i)) (z₀ : ∀ i, StackOver.Hom Q M(W i,m i,β i))
    (B : Fin ((n+1)+1) → D[Q.X]) (d : ∀ i, B i ⟶ B i)
    (b : ∀ i j (s : I(Q,Y)),
      Cell(Q.X,schemeStack Y.scheme;(z₀ i).left.vcomp ev(W i,m i,β i,f i,j),s) →
        (B i ⟶ tg(Y,hQ,complexDual K,s)))
    (H : RelativeDmCotangentPresentation Q.toBase)
    (Ar : ∀ j : Fin (n+1), BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack)
      (B j.succ))
    {γ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,γ)) (P : PrestableTheory Y k γ) (μ : P.CurveModel)
    (ω : Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p))

/-- An arm of an ordered comparison has no line at the trivial character when its own character is
not trivial. -/
theorem bigJFixed_class_lines (Q : StackInGroupoids.{0}) {n : ℕ} (κ : Fin n → Fin 1 →₀ ℤ)
    (hκ : ∀ j, κ j ≠ 0) (T : Fin n → Mod[Q]) :
    ∀ A ∈ (List.ofFn fun j => ((singleFunctor Mod[Q] 0).obj
        (if (0 : Fin 1 →₀ ℤ) = κ j then T j else 0))⟦(1 : ℤ)⟧).reverse,
      IsZero A ∧ ∃ M : Mod[Q], Vec[Q] M ∧ Nonempty ((singleFunctor Mod[Q] (-1)).obj M ≅ A) := by
  intro A hA
  rw [List.mem_reverse,List.mem_ofFn] at hA
  obtain ⟨j,rfl⟩ := hA
  have hz : IsZero (((singleFunctor Mod[Q] 0).obj
      (if (0 : Fin 1 →₀ ℤ) = κ j then T j else 0))⟦(1 : ℤ)⟧) := by
    rw [ite_eq_right (fun h => hκ j h.symm)]
    exact (shiftFunctor D[Q] (1 : ℤ)).map_isZero ((singleFunctor Mod[Q] 0).map_isZero (isZero_zero _))
  exact ⟨hz,0,isFiniteLocallyFree_of_isZero.{1,1,1} (isZero_zero _),
    ⟨((singleFunctor Mod[Q] (-1)).map_isZero (isZero_zero _)).iso hz⟩⟩

/-- **An ordered comparison at the trivial character.** Take an ordered comparison of a series of
arms, a total piece at the same loop and node actions, and the unipotent summands of the domains of
the arms with their complements. Then the domain of the centre is its own unipotent summand, the
sections have the ordered normalization at the trivial character, and the sum of the unipotent
summands splits off the sum of the domains with the sum of the complements of the arms. -/
theorem bigJFixed_class_output
    (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (Lc : Fin (n+1) → (Fin 1 →₀ ℤ) → D[Q.X]) :
    let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) ι) X
    let Z := complexDual K
    let yv := fun i j => (z₀ i).left.vcomp ev(W i,m i,β i,f i,j)
    let Tg := fun s : I(Q,Y) => tg(Y,hQ,Z,s)
    ∀ (_ : bigJFixed_series_output hQ A₀ φY pt hW act α m u v c a f β z₀ B d b H Ar sI Lc g P μ ω)
    (A : D[Q.X]) (x : A ⟶ A)
    (w : ∀ i (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,γ,𝟙 Y.over,i),s) →
      (A ⟶ Tg s))
    (F : BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack) A) (ew : _)
    (_ : bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ ω A x w ew)
    (_ : bigJFixed_based_model hQ A₀ φY P g ew ω F.t F.l F.ψ H F.p F.m)
    (t : Fin (n+1) → I(Q,Y))
    (L : ∀ j, Cell(Q.X,schemeStack Y.scheme;yv 0 (u j),t j))
    (R : ∀ j, Cell(Q.X,schemeStack Y.scheme;yv j.succ (v j),t j))
    (e : ∀ j, (Tg (t j)) ⟶ (Tg (t j)))
    (_ : ∀ j, bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) (Q.toBase.vcomp (schemeStackMap pt.left)) Z α (t j) (e j))
    (_ : ∀ j, Triangle.mk (Ar j).p (Ar j).t (Ar j).m ∈ distTriang D[Q.X])
    (vi : ∀ j, (Ar j).P ⟶ (Ar j).P) (_ : ∀ j, (Ar j).t ≫ vi j = (Ar j).l ≫ (Ar j).t)
    (_ : ∀ j, vi j ≫ (Ar j).m = (Ar j).m)
    (_ : ∀ j, PerfectAmplitudeComplex Q.X hQ.1 (Ar j).P)
    {Ya Ca : Fin (n+1) → D[Q.X]} (Ta : ∀ j, Retract (Ya j) (Ar j).P)
    (_ : ∀ j, bigJFixed_spectral_retract ((fun v : (Ar j).P ⟶ (Ar j).P => v ≫ v)^[2]
      (vi j - 𝟙 (Ar j).P)) (Ta j))
    (ka : ∀ j, Ya j ⊞ Ca j ≅ (Ar j).P) (_ : ∀ j, biprod.inl ≫ (ka j).hom = (Ta j).i),
    ∃ (r : ∀ i, A ⟶ B i)
      (C : BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (B 0)),
      let Dp : ∀ i, BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (B i) :=
        Fin.cons (α := fun i => BigJFixedBasedPiece _ (B i)) C Ar
      let Yi : Fin ((n+1)+1) → D[Q.X] := Fin.cons (α := fun _ => D[Q.X]) C.P Ya
      let va : ∀ i, (Dp i).P ⟶ (Dp i).P := Fin.cons (α := fun i => (Dp i).P ⟶ (Dp i).P) (𝟙 C.P) vi
      let Ti : ∀ i, Retract (Yi i) (Dp i).P :=
        Fin.cons (α := fun i => Retract (Yi i) (Dp i).P) (Retract.refl C.P) Ta
      bigJFixed_series_origin hQ A₀ φY (f 0) (z₀ 0) (b 0) H (Dp 0) ∧
      bigJFixed_based_series (dmFiniteTypeProperStacks.IsProperStack Q) B (Dp 0) (fun j => Dp j.succ)
        F sI Lc r ∧
      bigJFixed_weight_normalization B (fun j => Tg (t j)) (x - 𝟙 A) (fun i => d i - 𝟙 (B i))
        (fun j => e j - 𝟙 (Tg (t j))) r (fun j => b 0 (u j) (t j) (L j))
        (fun j => b j.succ (v j) (t j) (R j)) ∧
      (∀ l s (_ : Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,γ,𝟙 Y.over,l),s))
        (η : Cell(Q.X,schemeStack Y.scheme;yv (c l) (a l),s)),
        w l s ‹_› = r (c l) ≫ b (c l) (a l) s η) ∧
      (∀ i, Triangle.mk (Dp i).p (Dp i).t (Dp i).m ∈ distTriang D[Q.X]) ∧
      (∀ i, (Dp i).t ≫ va i = (Dp i).l ≫ (Dp i).t) ∧
      (∀ i, va i ≫ (Dp i).m = (Dp i).m) ∧
      (∀ i, Epi ((homologyFunctor Mod[Q.X] 0).map (Dp i).t)) ∧
      (∀ i, PerfectAmplitudeComplex Q.X hQ.1 (Dp i).P) ∧
      PerfectAmplitudeComplex Q.X hQ.1 (⨁ fun i => (Dp i).P) ∧
      (∀ i, bigJFixed_spectral_retract ((fun v : (Dp i).P ⟶ (Dp i).P => v ≫ v)^[2]
        (va i - sI 0 (Dp i).P)) (Ti i)) ∧
      (Ti 0).r ≫ (Ti 0).i = 𝟙 (Dp 0).P ∧
      ∀ {M : D[Q.X]} (_ : M ≅ ⨁ Ca), ∃ j : (⨁ Yi) ⊞ M ≅ ⨁ fun i => (Dp i).P,
        biprod.inl ≫ j.hom = biproduct.map fun i => (Ti i).i := by
  intro sI Z yv Tg out A x w F ew orb mod t L R e act' tri vi hvi hvm hP Ya Ca Ta hTa ka hka
  have one : ∀ X : D[Q.X], sI 0 X = 𝟙 X := fun X => bigJFixed_character_zero _ X
  obtain ⟨r,C,horig,hser,hnorm,hval⟩ :=
    (bigJFixed_series_output_iff ..).mp out A x w F ew orb mod t L R e act'
  have hl := bigJFixed_series_origin_loop hQ A₀ φY (f 0) (z₀ 0) (b 0) H C horig
  obtain ⟨tri₀,hP₀⟩ := bigJFixed_series_origin_based hQ A₀ φY m f β z₀ B b H C horig
  refine ⟨r,C,?_⟩
  intro Dp Yi va Ti
  have tri' : ∀ i, Triangle.mk (Dp i).p (Dp i).t (Dp i).m ∈ distTriang D[Q.X] := Fin.cases tri₀ tri
  have hP' : ∀ i, PerfectAmplitudeComplex Q.X hQ.1 (Dp i).P := Fin.cases hP₀ hP
  have hT₀ : bigJFixed_spectral_retract ((fun v : C.P ⟶ C.P => v ≫ v)^[2] (𝟙 C.P - sI 0 C.P))
      (Retract.refl C.P) := by
    rw [one, sub_self]
    exact bigJFixed_spectral_whole C.P
  refine ⟨horig,hser,?_,hval,tri',
    Fin.cases ((Category.comp_id _).trans ((congrArg (· ≫ C.t) hl).trans (Category.id_comp _)).symm) hvi,
    Fin.cases (Category.id_comp _) hvm,fun i => bigJFixed_series_epi hQ H (tri' i),hP',
    bigJFixed_perfect_biproduct hQ.1 _ hP',Fin.cases hT₀ fun j => (one (Ar j).P).symm ▸ hTa j,Category.id_comp _,?_⟩
  · exact (bigJFixed_equivariant_normalization_iff ..).mp hnorm (fun X => 𝟙 X)
      (fun f => (Category.id_comp f).trans (Category.comp_id f).symm)
      (fun X => (CategoryTheory.Functor.map_id _ _).symm)
  · intro M eM
    exact bigJFixed_pieces_split (X := fun i => (Dp i).P) (Y := Yi) Ti (Category.id_comp _) ka hka eM

end HodgeAtoms.Stack
