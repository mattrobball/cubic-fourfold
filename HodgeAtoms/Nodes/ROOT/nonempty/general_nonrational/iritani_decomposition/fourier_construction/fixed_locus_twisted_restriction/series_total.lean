module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_active
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_packet
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_side
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_split.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_summand
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_summand.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sections_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le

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
    (i₀ : St (OnBase F).X ⟶ St M(Y,k,Δ).X) (w : StackOver.Hom W (OnBase F))
    (c₁ : (w.left ≫ i₀ : St W.X ⟶ St M(Y,k,Δ).X) ≅ x.left)
    (e₁ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj N)))
    (e₂ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (DerivedCategory.Q.obj P.theory.pot.resolution))))
    (e₃ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack))))
    (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅
      complexDual ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))

open scoped ZeroObject
open CategoryTheory.Pretriangulated DerivedCategory
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))

omit A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w c₁ e₁ e₂ e₃ Θ in
/-- The relative cotangent complex has no cohomology in degree one, so the second map of a
triangle starting at it is an epimorphism on cohomology in degree zero. -/
theorem bigJFixed_series_epi (O : RelativeDmCotangentPresentation W.toBase) {G T : D[W.X]}
    {p : O.cotangentObject hQ.1 (SDM base).isAlgebraicStack ⟶ G} {t : G ⟶ T}
    {m : T ⟶ (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack)⟦(1 : ℤ)⟧}
    (tri : Triangle.mk p t m ∈ distTriang D[W.X]) :
    Epi ((homologyFunctor (DifferentialStackModules W.X) 0).map t) := by
  have := relativeDmCotangent_isLE O hQ.1 (SDM base).isAlgebraicStack
  exact (HomologySequence.epi_homologyMap_mor₂_iff _ tri 0 1).mpr
    ((isZero_of_isLE (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) 0 1 (by decide) (hX := this)).eq_of_tgt _ _)

/-- One test point of a marked family gives one based piece with its section action and its domain
action, together with all facts about its triangle, and at every character of the acting torus one
common choice of its absolute, relative, section and domain weights. -/
theorem bigJFixed_series_total
    (hK : IsBundleComplex K) (O : RelativeDmCotangentPresentation W.toBase)
    (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (hz : ∀ χ : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial base χ) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ χ 0))
    (τ : Torus ⟶ Torus) (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) :
  let liftWt := fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
    (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
  (∀ i, τ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (liftWt i) =
    TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (liftWt (emb i))) →
  let z₁ := z ≫ (((Iso₀).hom.hom.hom ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom)
  let g₁ := w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))
  bigJFixed_series_active P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w.left c₁ g₁ e₁ e₂ e₃ Θ →
  ∀ (W₁ : SplitTorusWeightSummandsObjData 1 F hF ((dmStackDerivedPullback i₀ P.theory.hM hF).obj N) e₁),
  let R := dmStackDerivedPullback x.left P.theory.hM hQ.1
  let V := DerivedCategory.Q.obj P.theory.pot.resolution
  let Vx : D[W.X] := R.obj V
  let U' := Us(P.p,P.q)
  let π : St U' ⟶ St M(Y,k,Δ).X := fst(P.p,P.q)
  let L' := dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU
  let V' := L'.obj (complexDual K)
  let N' := (R*(π,P.theory.hM,P.theory.hU)).obj V'
  let S : D[W.X] := R.obj N'
  let sI := fun (i : Fin 1 →₀ ℤ) (X : D[W.X]) => derivedUnitAction (Z := W.X)
    (dmMonomialEndo (W.toBase.vcomp (schemeStackMap z.left)) i) X
  ∃ (d : Vx ⟶ Vx) (s : (R.obj N') ⟶ (R.obj N'))
    (ev : ∀ (j : Fin k) (t : StackInGroupoids.Hom W.X (schemeStack Y.scheme)),
      Cell(W.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
        ((R.obj N') ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)))
    (Θx : Vx ≅ complexDual (R.obj N'))
    (D : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (R.obj N'))
    (y : D.P ⟶ D.P),
  d ≫ Θx.hom = Θx.hom ≫ complexDualMap s ∧
  bigJFixed_cartesian_orbit hQ (complexDual K) pt hT act α x P μ v (R.obj N') s ev (Iso.refl _) ∧
  bigJFixed_based_model hQ A₀ φ₀ P x (Iso.refl _) v D.t D.l D.ψ O D.p D.m ∧
  Triangle.mk D.p D.t D.m ∈ distTriang D[W.X] ∧
  (D.t ≫ y = D.l ≫ D.t ∧ y ≫ D.m = D.m) ∧
  Epi ((homologyFunctor (DifferentialStackModules W.X) 0).map D.t) ∧
  PerfectAmplitudeComplex W.X hQ.1 D.P ∧
  (∃ K : (etaleLocallyPerfect W.X.toSchPseudofunctor).FullSubcategory,
    Nonempty (R.obj N' ≅ (etaleDerivedModuleEquivalence W.X hQ.1).functor.obj K.obj.obj)) ∧
  ∀ i : Fin 1 →₀ ℤ, ∃ (A R₀ X U : D[W.X]) (Pr : Retract R₀ Vx) (Pt : Retract X D.P) (M : Retract U S),
    bigJFixed_spectral_retract (d - sI i Vx) Pr ∧
    bigJFixed_spectral_retract ((show S ⟶ S from s) - sI i S) M ∧
    bigJFixed_spectral_retract ((fun v : D.P ⟶ D.P => v ≫ v)^[2] (y - sI i D.P)) Pt ∧
    Θx.hom ≫ (D.ψ ≫ D.t) ≫ Pt.r ≫ Pt.i = Pr.r ≫ Pr.i ≫ Θx.hom ≫ (D.ψ ≫ D.t) ∧
    (∃ (l : A ⟶ R₀) (δ : X ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk l (Pr.i ≫ Θx.hom ≫ (D.ψ ≫ D.t) ≫ Pt.r) δ ∈ distTriang D[W.X]) ∧
    (∃ (a : A ⟶ complexDual U) (δ : X ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk a (complexDualMap M.r ≫ (D.ψ ≫ D.t) ≫ Pt.r) δ ∈ distTriang D[W.X]) ∧
    (∀ l, emb l = i → Nonempty ((dmStackDerivedPullback w.left hF hQ.1).obj
      (W₁.summand (Multiplicative.ofAdd l)) ≅ A)) ∧
    (i ∉ Set.range emb → IsZero A) ∧
    (∀ l, emb l = i → Nonempty ((dmStackDerivedPullback w.left hF hQ.1).obj
      ((mkSplitTorusWeightSummandsObjData 1 F hF _ e₂).summand (Multiplicative.ofAdd l)) ≅ R₀)) ∧
    (i ∉ Set.range emb → IsZero R₀) := by
  intro liftWt he z₁ g₁ h W₁ R V Vx U' π L' V' N' S sI
  obtain ⟨u,d,t,s,ev,Θx,D,y,c,j,φ,-,hs,orb,mod,-,⟨-,hy,hm⟩,-,-,spl,h1,h2,h3⟩ :=
    bigJFixed_series_model P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w.left c₁ g₁ e₁ e₂ e₃ Θ h O
  have tri := bigJFixed_based_triangle (hm := mod) ..
  have perf := bigJFixed_sections_perfect P hQ.1 x.left hK
  refine ⟨d,s,ev,Θx,D,y,hs,orb,mod,tri,⟨hy,hm⟩,bigJFixed_series_epi hQ O tri,
    bigJFixed_based_perfect (hm := mod) ..,perf,fun i => ?_⟩
  obtain ⟨A,R₀,X,P₁,P₂,P₄,q₁,sm,hit,miss,hit₂,miss₂⟩ := bigJFixed_series_packet P.theory.hM F hF i₀ hQ.1 w
    x.left c₁ z hz τ emb he e₁ e₂ e₃ W₁ (mkSplitTorusWeightSummandsObjData 1 F hF _ e₂) u d t y _ c j Θx
    D.ψ D.t spl h1 h2 h3 i
  obtain ⟨U,M,hM,hT',α',δ',tr'⟩ := bigJFixed_series_side hQ.1 perf Θx P₂ d s _ hs P₄ P₁ _ c j D.ψ D.t y sm
  obtain ⟨q₂,-,hc,δ,tr₂,-⟩ := (bigJFixed_series_summand_iff ..).mp sm
  exact ⟨A,R₀,X,U,P₂,P₄,M,q₂,hM,hT',hc,⟨_,δ,tr₂⟩,⟨α',δ',tr'⟩,hit,miss,hit₂,miss₂⟩

end HodgeAtoms.Stack
