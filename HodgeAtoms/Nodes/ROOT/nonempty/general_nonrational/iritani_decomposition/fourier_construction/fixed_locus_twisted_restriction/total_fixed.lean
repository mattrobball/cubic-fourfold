module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_model_fixed
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.mkSplitTorusWeightSummandsObjData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_theory_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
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
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Us(" p "," q ")" => twoFibreProductStack p q
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))

local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor _ 1).X hF (trivialDmStackGroupAction (Tor _ 1) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)




open CategoryTheory.Pretriangulated

/-- A retract with the same projector as a spectral retract is a spectral retract. -/
theorem bigJFixed_spectral_of_projector {C : Type*} [Category* C] [Preadditive C] {T X X' : C}
    {d : T ⟶ T} {P : Retract X T} {R : Retract X' T} (h : R.r ≫ R.i = P.r ≫ P.i)
    (hP : bigJFixed_spectral_retract d P) : bigJFixed_spectral_retract d R := by
  obtain ⟨h₁,h₂,h₃⟩ := (bigJFixed_spectral_retract_iff ..).mp hP
  refine (bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,h ▸ h₃⟩
  · have e : R.i = R.i ≫ P.r ≫ P.i := by rw [← h,R.retract_assoc]
    rw [e,Category.assoc,Category.assoc,h₁,comp_zero,comp_zero]
  · have e : R.r = (P.r ≫ P.i) ≫ R.r := by rw [← h,Category.assoc,R.retract,Category.comp_id]
    rw [e,← Category.assoc,← Category.assoc,h₂,zero_comp,zero_comp]

variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    {W : StackOver base} (hQ : IsSeparatedDMFiniteType W) (x : StackOver.Hom W M(Y,k,Δ))
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {G : Over base} (pt : Over.mk (𝟙 base) ⟶ G)
      (hT : IsDeligneMumford (groupSchemeActionProduct G YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct G YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[G,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p))
    (J : RelativeDmCotangentPresentation M(Y,k,Δ).toBase)
    {N L : D[M(Y,k,Δ).X]}
    (r : N ⟶ (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack)) (a : N ⟶ DerivedCategory.Q.obj P.theory.pot.resolution)
    (tr : P.theory.pot.presentation.cotangentObject P.theory.hM P.theory.hB ⟶ L⟦(1 : ℤ)⟧)
    (out : L⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧)
    (F : FppfSliceStack base) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : St (OnBase F).X ⟶ St M(Y,k,Δ).X) (w₁ : St W.X ⟶ St (OnBase F).X)
    (c₁ : w₁ ≫ i₀ ≅ x.left) (g₁ : St W.X ⟶ St (schemeStack (Tor base 1).X.left))
    (e₁ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj N)))
    (e₂ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (DerivedCategory.Q.obj P.theory.pot.resolution))))
    (e₃ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack))))
    (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅
      complexDual ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))

/-- The based piece of the total curve at a test point, together with the fixed theory. When the
complex of a perfect obstruction theory of the test stack is the weight zero summand of the pulled
back absolute theory, with the induced map, then for every spectral summand of the sections and of
the domain term at the trivial character the three summands form the fixed triangle, and the map
of the fixed theory to the reference cotangent complex is again an obstruction theory. -/
theorem bigJFixed_total_fixed
    (h : bigJFixed_series_active P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃ Θ)
    (O : RelativeDmCotangentPresentation W.toBase)
    {pF : St W.X ⟶ St (schemeStack base)}
    (E : RelativePerfectObstructionTheory pF hQ.1 (SDM base).isAlgebraicStack)
    (Rt : Retract (C := D[W.X]) (DerivedCategory.Q.obj E.resolution)
      ((dmStackDerivedPullback x.left P.theory.hM hQ.1).obj N))
    (hRt : Rt.r ≫ Rt.i =
      ((dmEtaleDerivedTriangleComparison i₀ w₁ x.left c₁ hF P.theory.hM hQ.1).app N).inv ≫
        (dmStackDerivedPullback w₁ hF hQ.1).map (derivedWeightProjector 1 F hF _ e₁ 1) ≫
        ((dmEtaleDerivedTriangleComparison i₀ w₁ x.left c₁ hF P.theory.hM hQ.1).app N).hom)
    (wF : (x.left ≫ M(Y,k,Δ).toBase : St W.X ⟶ St (schemeStack base)) ≅ pF ≫ 𝟙 (St (schemeStack base)))
    (wO : (x.left ≫ M(Y,k,Δ).toBase : St W.X ⟶ St (schemeStack base)) ≅
      W.toBase ≫ 𝟙 (St (schemeStack base)))
    (hE : E.morphism = Rt.i ≫ (dmStackDerivedPullback x.left P.theory.hM hQ.1).map r ≫
      (RelativeDmCotangentDescent P.theory.hM hQ.1 (SDM base).isAlgebraicStack
        (SDM base).isAlgebraicStack M(Y,k,Δ).toBase pF x.left (𝟙 _) wF J E.presentation).val) :
  let R := dmStackDerivedPullback x.left P.theory.hM hQ.1
  let V := DerivedCategory.Q.obj P.theory.pot.resolution
  let K₀ := J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack
  let Ux : D[W.X] := R.obj N
  let Vx : D[W.X] := R.obj V
  let Kx : D[W.X] := R.obj K₀
  let U := Us(P.p,P.q)
  let π : St U ⟶ St M(Y,k,Δ).X := fst(P.p,P.q)
  let L' := dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU
  let V' := L'.obj (complexDual K)
  let N' := (R*(π,P.theory.hM,P.theory.hU)).obj V'
  let BA : D[W.X] := R.obj N'
  ∃ (u : Ux ⟶ Ux) (d : Vx ⟶ Vx) (t : Kx ⟶ Kx) (s : (R.obj N') ⟶ (R.obj N'))
    (ev : ∀ (j : Fin k) (t : StackInGroupoids.Hom W.X (schemeStack Y.scheme)),
      Cell(W.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
        ((R.obj N') ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)))
    (Θx : Vx ≅ complexDual (R.obj N'))
    (D : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (R.obj N'))
    (y : D.P ⟶ D.P) (c : R.obj (L⟦(1 : ℤ)⟧) ⟶ Ux⟦(1 : ℤ)⟧) (j : R.obj (L⟦(1 : ℤ)⟧) ≅ D.P)
    (φ : Ux ⟶ O.cotangentObject hQ.1 (SDM base).isAlgebraicStack),
  (∃ i : R.obj (complexDual N') ≅ complexDual (R.obj N'),
    i.hom = dualPullback P.theory.hM hQ.1 x.left N' ∧ Θx = R.mapIso Θ ≪≫ i) ∧
  d ≫ Θx.hom = Θx.hom ≫ complexDualMap s ∧
  bigJFixed_cartesian_orbit hQ (complexDual K) pt hT act α x P μ v (R.obj N') s ev (Iso.refl _) ∧
  bigJFixed_based_model hQ A₀ φ₀ P x (Iso.refl _) v D.t D.l D.ψ O D.p D.m ∧
  complexDualMap s ≫ D.ψ = D.ψ ≫ D.l ∧
  (D.p ≫ D.l = D.p ∧ D.t ≫ y = D.l ≫ D.t ∧ y ≫ D.m = D.m) ∧
  R.map a ≫ Θx.hom ≫ D.ψ = φ ≫ D.p ∧ c ≫ φ⟦(1 : ℤ)⟧' = j.hom ≫ D.m ∧
  bigJFixed_series_split u d t y (R.map a) c j Θx D.ψ D.t ∧
  bigJFixed_series_torus P.theory.hM hQ.1 F hF i₀ x.left w₁ c₁ g₁ e₁ u ∧
  bigJFixed_series_torus P.theory.hM hQ.1 F hF i₀ x.left w₁ c₁ g₁ e₂ d ∧
  bigJFixed_series_torus P.theory.hM hQ.1 F hF i₀ x.left w₁ c₁ g₁ e₃ t ∧
  bigJFixed_series_moving u d t y (R.map a) ∧
  ∀ (sI : ∀ X : D[W.X], X ⟶ X) (_ : ∀ X, sI X = 𝟙 X) {Y₀ Xt : D[W.X]} (Pf : Retract Y₀ BA)
    (Pt : Retract Xt D.P), bigJFixed_spectral_retract ((show BA ⟶ BA from s) - sI BA) Pf →
    bigJFixed_spectral_retract ((fun v : D.P ⟶ D.P => v ≫ v)^[2] (y - sI D.P)) Pt →
    ∃ (α : DerivedCategory.Q.obj E.resolution ⟶ complexDual Y₀)
      (δ : Xt ⟶ (DerivedCategory.Q.obj E.resolution)⟦(1 : ℤ)⟧)
      (φ' : DerivedCategory.Q.obj E.resolution ⟶ O.cotangentObject hQ.1 (SDM base).isAlgebraicStack),
      Triangle.mk α (complexDualMap Pf.r ≫ (D.ψ ≫ D.t) ≫ Pt.r) δ ∈ distTriang D[W.X] ∧
      α ≫ complexDualMap Pf.r ≫ D.ψ = φ' ≫ D.p ∧
      δ ≫ φ'⟦(1 : ℤ)⟧' = Pt.i ≫ D.m ∧
      IsIso ((DerivedCategory.homologyFunctor _ 0).map φ') ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ') := by
  intro R V K₀ Ux Vx Kx U π L' V' N' BA
  obtain ⟨u,d,t,s,ev,Θx,D,y,c,j,φ,h₁,h₂,h₃,h₄,h₅,⟨h₆,h₇,h₈⟩,h₉,h₁₀,h₁₁,t₁,t₂,t₃,hm,hφ⟩ :=
    bigJFixed_series_model_fixed P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃ Θ h O
  refine ⟨u,d,t,s,ev,Θx,D,y,c,j,φ,h₁,h₂,h₃,h₄,h₅,⟨h₆,h₇,h₈⟩,h₉,h₁₀,h₁₁,t₁,t₂,t₃,hm,?_⟩
  intro sI hsI Y₀ Xt Pf Pt hPf hPt
  let σ := dmMonomialEndo g₁ (1 : TauCeti.SplitTorus.characterGroup (Fin 1))
  have hone : ∀ X : D[W.X], derivedUnitAction (Z := W.X) σ X = 𝟙 X := fun X =>
    bigJFixed_character_zero g₁ X
  have hR := bigJFixed_spectral_of_projector (R := Rt) (by
      refine hRt.trans ?_
      change _ = (_ ≫ _) ≫ _ ≫ _
      rw [← (mkSplitTorusWeightSummandsObjData 1 F hF _ e₁).split_r_i 1,CategoryTheory.Functor.map_comp]
      simp only [Category.assoc]
      rfl)
    ((bigJFixed_series_torus_iff ..).mp t₁ 1 (mkSplitTorusWeightSummandsObjData 1 F hF _ e₁))
  rw [hsI] at hPf hPt
  obtain ⟨α',δ,tri,q₁,q₂⟩ := bigJFixed_fixed_triangle h₁₁ s h₂ σ hone Rt Pf _ Pt hR
    ((congrArg (fun q : BA ⟶ BA => bigJFixed_spectral_retract ((show BA ⟶ BA from s) - q) Pf) (hone BA)).mpr hPf)
    ((bigJFixed_series_torus_iff ..).mp t₃ 1 (mkSplitTorusWeightSummandsObjData 1 F hF _ e₃))
    ((congrArg (fun q : D.P ⟶ D.P => bigJFixed_spectral_retract
      ((fun v : D.P ⟶ D.P => v ≫ v)^[2] (y - q)) Pt) (hone D.P)).mpr hPt) φ D.p D.m h₉ h₁₀ h₈
  obtain ⟨-,-,i₁,i₂⟩ := bigJFixed_fixed_theory_arrow P.theory.hM hQ.1 (SDM base).isAlgebraicStack x.left J E O r
    hR hR wF wO hE
  have e := (congrArg (fun f : Ux ⟶ O.cotangentObject hQ.1 (SDM base).isAlgebraicStack => Rt.i ≫ f)
    (hφ wO)).symm
  exact ⟨α',δ,Rt.i ≫ φ,tri,q₁,q₂,
    (congrArg (fun q => IsIso ((DerivedCategory.homologyFunctor _ 0).map q)) e).mp i₁,
    (congrArg (fun q => Epi ((DerivedCategory.homologyFunctor _ (-1)).map q)) e).mp i₂⟩

end HodgeAtoms.Stack
