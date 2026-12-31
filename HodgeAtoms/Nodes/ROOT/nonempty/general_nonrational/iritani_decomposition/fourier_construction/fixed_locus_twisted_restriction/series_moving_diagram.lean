module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_output.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin_loop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_biproduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_total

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

omit pt hW act α u v c a d Ar g P μ ω in
/-- The first piece of an ordered comparison has a distinguished triangle and a perfect domain. -/
theorem bigJFixed_series_origin_based
    (C : BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (B 0))
    (h : bigJFixed_series_origin hQ A₀ φY (f 0) (z₀ 0) (b 0) H C) :
    Triangle.mk C.p C.t C.m ∈ distTriang D[Q.X] ∧ PerfectAmplitudeComplex Q.X hQ.1 C.P := by
  obtain ⟨k,δ,g,P,μ,ρ,e,-,-,-,U,w,ew,j,ψ,-,hm,-,-⟩ := (bigJFixed_series_origin_iff ..).mp h
  exact ⟨bigJFixed_based_triangle (hm := hm) .., bigJFixed_based_perfect (hm := hm) ..⟩

/-- From an ordered comparison of a series of arms, a total piece at the same loop and node
actions, the moving diagram at one nonzero character. Only the weights of the pieces, of the nodes
and of the total at that character are used, with the rank of the total. -/
theorem bigJFixed_series_moving_diagram
    (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial base v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (i : Fin 1 →₀ ℤ) (hi : i ≠ 0)
    (Cn Bn : Fin (n+1) → StackFiniteLocallyFreeModule Q.X)
    (hc : ∀ j x t, ((Cn j).pullback x).rank t = 1)
    (hb : ∀ j x t, ((Bn j).pullback x).rank t = 1)
    (κ : Fin (n+1) → Fin 1 →₀ ℤ) :
    let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) ι) X
    let Lc := fun (j : Fin (n+1)) (ι : Fin 1 →₀ ℤ) => ((singleFunctor Mod[Q.X] 0).obj
      (if ι = κ (Fin.revPerm j) then EtaleOf (Cn (Fin.revPerm j)) ⊗ EtaleOf (Bn (Fin.revPerm j))
        else 0))⟦(1 : ℤ)⟧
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
    (y : F.P ⟶ F.P) (_ : F.t ≫ y = F.l ≫ F.t)
    (_ : PerfectAmplitudeComplex Q.X hQ.1 F.P)
    (_ : ∃ K : (etaleLocallyPerfect Q.X.toSchPseudofunctor).FullSubcategory,
      Nonempty (A ≅ (etaleDerivedModuleEquivalence Q.X hQ.1).functor.obj K.obj.obj))
    (t : Fin (n+1) → I(Q,Y))
    (_ : ∀ j, Cell(Q.X,schemeStack Y.scheme;yv 0 (u j),t j))
    (_ : ∀ j, Cell(Q.X,schemeStack Y.scheme;yv j.succ (v j),t j))
    (e : ∀ j, (Tg (t j)) ⟶ (Tg (t j)))
    (_ : ∀ j, bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) (Q.toBase.vcomp (schemeStackMap pt.left)) Z α (t j) (e j))
    (_ : ∀ j, Triangle.mk (Ar j).p (Ar j).t (Ar j).m ∈ distTriang D[Q.X])
    (vi : ∀ j, (Ar j).P ⟶ (Ar j).P) (_ : ∀ j, (Ar j).t ≫ vi j = (Ar j).l ≫ (Ar j).t)
    (_ : ∀ j, vi j ≫ (Ar j).m = (Ar j).m)
    (_ : ∀ j, PerfectAmplitudeComplex Q.X hQ.1 (Ar j).P)
    {F₀ : D[Q.X]} (R₁ : Retract F₀ (B 0)) (_ : bigJFixed_spectral_retract (d 0 - sI i (B 0)) R₁)
    {Fi : Fin (n+1) → D[Q.X]} (Rb : ∀ j, Retract (Fi j) (B j.succ))
    (_ : ∀ j, bigJFixed_spectral_retract (d j.succ - sI i (B j.succ)) (Rb j))
    {Nd : Fin (n+1) → D[Q.X]} (Tn : ∀ j, Retract (Nd j) (Tg (t j)))
    (_ : ∀ j, bigJFixed_spectral_retract (e j - sI i (Tg (t j))) (Tn j))
    (N : Fin (n+1) → StackFiniteLocallyFreeModule Q.X) (Pn : Fin (n+1) → Mod[Q.X])
    (_ : ∀ j, Vec[Q.X] (Pn j)) (_ : ∀ j, Nonempty (EtaleOf (N j) ≅ (Pn j).dual))
    (_ : ∀ j, Nonempty (complexDual (Nd (Fin.revPerm j)) ≅ (singleFunctor _ 0).obj (Pn j)))
    {Ya Ea : Fin (n+1) → D[Q.X]} (Ta : ∀ j, Retract (Ya j) (Ar j).P)
    (_ : ∀ j, bigJFixed_spectral_retract ((fun v : (Ar j).P ⟶ (Ar j).P => v ≫ v)^[2]
      (vi j - sI i (Ar j).P)) (Ta j))
    (_ : ∀ j, ∃ (a : Ea j ⟶ complexDual (Fi j)) (δ : Ya j ⟶ (Ea j)⟦(1 : ℤ)⟧),
      Triangle.mk a (complexDualMap (Rb j).r ≫ ((Ar j).ψ ≫ (Ar j).t) ≫ (Ta j).r) δ ∈
        distTriang D[Q.X])
    {X : D[Q.X]} (Pt : Retract X F.P)
    (_ : bigJFixed_spectral_retract ((fun v : F.P ⟶ F.P => v ≫ v)^[2] (y - sI i F.P)) Pt)
    (_ : ∀ y : GeometricPoint Q.X, Rk(hQ.1,y,X) =
      ((List.ofFn fun j => Lc j i).reverse.map (bigJFixed_point_rank hQ.1 y)).sum +
        Rk(hQ.1,y,(⨁ (Fin.cons (α := fun _ => D[Q.X]) 0 Ya))))
    {Rc R₀ A₁ : D[Q.X]} (Θ : Rc ≅ complexDual A) (Pr : Retract R₀ Rc) (aR : Rc ⟶ Rc)
    (_ : bigJFixed_spectral_retract (aR - sI i Rc) Pr) (_ : aR ≫ Θ.hom = Θ.hom ≫ complexDualMap x)
    (_ : Θ.hom ≫ (F.ψ ≫ F.t) ≫ Pt.r ≫ Pt.i = Pr.r ≫ Pr.i ≫ Θ.hom ≫ (F.ψ ≫ F.t))
    {l : A₁ ⟶ R₀} {δ : X ⟶ A₁⟦(1 : ℤ)⟧}
    (_ : Triangle.mk l (Pr.i ≫ Θ.hom ≫ (F.ψ ≫ F.t) ≫ Pt.r) δ ∈ distTriang D[Q.X])
    (hit miss : D[Q.X] → Prop) (_ : hit A₁) (_ : miss A₁)
    (T : D[Q.X]) (Rarm : Fin (n+1) → D[Q.X]) (_ : Nonempty (complexDual F₀ ≅ T))
    (_ : ∀ j, Nonempty (Ea (Fin.revPerm j) ≅ Rarm j)),
    let S := fun j => if i = κ j then stackFiniteLocallyFree_dual
      (stackFiniteLocallyFree_tensor (Cn j) (Bn j)) else stackFiniteLocallyFree_zero Q.X
    ∃ A₀ A₁ : D[Q.X], hit A₀ ∧ miss A₀ ∧
        Nonempty (A₁ ≅ ⨁ (Fin.cons (α := fun _ => D[Q.X]) T Rarm)) ∧
        ∃ (NT : D[Q.X]) (WN : Fin (n+1) → D[Q.X])
          (P R₀ : Fin (n+1) → Mod[Q.X]) (V W X Y : D[Q.X])
          (n : NT ⟶ V) (a : V ⟶ W) (δ : W ⟶ NT⟦(1 : ℤ)⟧)
          (l : A₀ ⟶ W) (t : W ⟶ X) (u : X ⟶ A₀⟦(1 : ℤ)⟧)
          (j : A₁ ⟶ V) (b : V ⟶ Y) (v : Y ⟶ A₁⟦(1 : ℤ)⟧) (d : X ⟶ Y),
          Triangle.mk n a δ ∈ distTriang (D[Q.X]) ∧
          Triangle.mk l t u ∈ distTriang (D[Q.X]) ∧
          Triangle.mk j b v ∈ distTriang (D[Q.X]) ∧
          TrianglePath ((List.ofFn fun k => (DerivedCategory.singleFunctor Mod[Q.X] 0).obj (R₀ k)).map
            fun O => O⟦(1 : ℤ)⟧) d ∧ a ≫ t ≫ d = b ∧
          Nonempty (NT ≅ ⨁ WN) ∧
          (∀ j, Nonempty (WN j ≅ (DerivedCategory.singleFunctor Mod[Q.X] 0).obj (P j))) ∧
          (∀ j, Vec[Q.X] (P j)) ∧ (∀ j, Vec[Q.X] (R₀ j)) ∧
          (∀ j, Nonempty (EtaleOf (N j) ≅ (P j).dual)) ∧
          (∀ j, Nonempty (EtaleOf (S j) ≅ (R₀ j).dual)) := by
  intro sI Lc Z yv Tg out A x w F ew orb mod y hy hY perf t L R e act' tri vi hvi hvm hP F₀ R₁ hR₁ Fi Rb hRb
    Nd Tn hTn N Pn hpN hdN hwN Ya Ea Ta hTa hEa X Pt hPt hr Rc R₀ A₁ Θ Pr aR hPr hΘ hf l δ htri
    hit miss ha hm T Rarm hT hR
  obtain ⟨r,C,horig,hser,hnorm,-⟩ := (bigJFixed_series_output_iff ..).mp out A x w F ew orb mod t L R e act'
  have hl := bigJFixed_series_origin_loop hQ A₀ φY (f 0) (z₀ 0) (b 0) H C horig
  obtain ⟨tri₀,hP₀⟩ := bigJFixed_series_origin_based hQ A₀ φY m f β z₀ B b H C horig
  let Dp : ∀ k, BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (B k) :=
    Fin.cons (α := fun k => BigJFixedBasedPiece _ (B k)) C Ar
  have tri' : ∀ k, Triangle.mk (Dp k).p (Dp k).t (Dp k).m ∈ distTriang D[Q.X] := Fin.cases tri₀ tri
  have hP' : ∀ k, PerfectAmplitudeComplex Q.X hQ.1 (Dp k).P := Fin.cases hP₀ hP
  let Fa : Fin ((n+1)+1) → D[Q.X] := Fin.cons (α := fun _ => D[Q.X]) F₀ Fi
  let Ra : ∀ k, Retract (Fa k) (B k) := Fin.cons (α := fun k => Retract (Fa k) (B k)) R₁ Rb
  let va : ∀ k, (Dp k).P ⟶ (Dp k).P := Fin.cons (α := fun k => (Dp k).P ⟶ (Dp k).P) (𝟙 C.P) vi
  exact bigJFixed_series_diagram hQ.1 z hz i hi _ B (fun j => (Tg (t j))) Dp F Cn Bn hc hb κ r hser
    hnorm tri' y hy va
    (Fin.cases ((Category.comp_id _).trans ((congrArg (· ≫ C.t) hl).trans (Category.id_comp _)).symm) hvi)
    (Fin.cases (Category.id_comp _) hvm) rfl (fun k => bigJFixed_series_epi hQ H (tri' k)) hY
    (bigJFixed_perfect_biproduct hQ.1 _ hP') Ra (Fin.cases hR₁ hRb) Tn hTn N Pn hpN hdN hwN Ta hTa hEa
    Pt hPt hr perf Θ Pr aR hPr hΘ hf htri hit miss ha hm T Rarm hT hR

end HodgeAtoms.Stack
