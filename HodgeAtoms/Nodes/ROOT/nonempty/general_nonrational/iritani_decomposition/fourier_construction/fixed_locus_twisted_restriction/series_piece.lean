module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_active
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_cone
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cotangent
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
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {G : Over base} (pt : Over.mk (𝟙 base) ⟶ G)
      (hT : IsDeligneMumford (groupSchemeActionProduct G YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct G YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[G,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    (J : RelativeDmCotangentPresentation M(Y,k,Δ).toBase)
    {N L : D[M(Y,k,Δ).X]}
    (r : N ⟶ (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack)) (a : N ⟶ DerivedCategory.Q.obj P.theory.pot.resolution)
    (tr : P.theory.pot.presentation.cotangentObject P.theory.hM P.theory.hB ⟶ L⟦(1 : ℤ)⟧)
    (out : L⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧)
    (F : FppfSliceStack base) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : St (OnBase F).X ⟶ St M(Y,k,Δ).X)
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
local notation "Rk(" hQ "," x "," M ")" => bigJFixed_point_rank hQ x M

/-- One marked family over a connected fixed stack gives, at every test stack, one based piece with
its section action and its domain action, together with all facts about its triangle and one common
choice of its weights at every character. The rank of the domain weight at a character is the same
number at every geometric point of every test stack. -/
theorem bigJFixed_series_piece [ConnectedSpace (StackPoints (OnBase F).X)]
    (hK : IsBundleComplex K)
    (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (hz : ∀ χ : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial base χ) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ χ 0))
    (τ : Torus ⟶ Torus) (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ))
    (he : ∀ i, τ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (Finsupp.embDomain
        (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (Finsupp.embDomain
        (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-(emb i))))
    (W₁ : SplitTorusWeightSummandsObjData 1 F hF ((dmStackDerivedPullback i₀ P.theory.hM hF).obj N) e₁)
    (hA : ∀ l : Fin 1 →₀ ℤ, PerfectAmplitudeComplex (OnBase F).X hF (W₁.summand (Multiplicative.ofAdd l)))
    (hR : ∀ l : Fin 1 →₀ ℤ, PerfectAmplitudeComplex (OnBase F).X hF
      ((mkSplitTorusWeightSummandsObjData 1 F hF _ e₂).summand (Multiplicative.ofAdd l))) :
  let z₁ := z ≫ (((Iso₀).hom.hom.hom ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom)
  ∃ rk : (Fin 1 →₀ ℤ) → ℤ, ∀ {W : StackOver base} (hQ : IsSeparatedDMFiniteType W)
    (_ : GeometricPoint W.X) (x : StackOver.Hom W M(Y,k,Δ))
    (O : RelativeDmCotangentPresentation W.toBase) (w : StackOver.Hom W (OnBase F))
    (c₁ : (w.left ≫ i₀ : St W.X ⟶ St M(Y,k,Δ).X) ≅ x.left)
    (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p)),
  let g₁ := w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))
  bigJFixed_series_active P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w.left c₁ g₁ e₁ e₂ e₃ Θ →
  let sI := fun (i : Fin 1 →₀ ℤ) (X : D[W.X]) => derivedUnitAction (Z := W.X)
    (dmMonomialEndo (W.toBase.vcomp (schemeStackMap z.left)) i) X
  ∃ (B : D[W.X]) (s : B ⟶ B)
    (ev : ∀ (j : Fin k) (t : StackInGroupoids.Hom W.X (schemeStack Y.scheme)),
      Cell(W.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
        (B ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)))
    (D : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B)
    (y : D.P ⟶ D.P) (V : D[W.X]) (d : V ⟶ V) (Θx : V ≅ complexDual B),
  (∃ ew, bigJFixed_cartesian_orbit hQ (complexDual K) pt hT act α x P μ v B s ev ew ∧
    bigJFixed_based_model hQ A₀ φ₀ P x ew v D.t D.l D.ψ O D.p D.m) ∧
  d ≫ Θx.hom = Θx.hom ≫ complexDualMap s ∧
  Triangle.mk D.p D.t D.m ∈ distTriang D[W.X] ∧
  (D.t ≫ y = D.l ≫ D.t ∧ y ≫ D.m = D.m) ∧
  PerfectAmplitudeComplex W.X hQ.1 D.P ∧
  (∃ K : (etaleLocallyPerfect W.X.toSchPseudofunctor).FullSubcategory,
    Nonempty (B ≅ (etaleDerivedModuleEquivalence W.X hQ.1).functor.obj K.obj.obj)) ∧
  ∀ i : Fin 1 →₀ ℤ, ∃ (A R₀ X U : D[W.X]) (Pr : Retract R₀ V) (Pt : Retract X D.P) (M : Retract U B),
    bigJFixed_spectral_retract (d - sI i V) Pr ∧
    bigJFixed_spectral_retract (s - sI i B) M ∧
    bigJFixed_spectral_retract ((fun v : D.P ⟶ D.P => v ≫ v)^[2] (y - sI i D.P)) Pt ∧
    Θx.hom ≫ (D.ψ ≫ D.t) ≫ Pt.r ≫ Pt.i = Pr.r ≫ Pr.i ≫ Θx.hom ≫ (D.ψ ≫ D.t) ∧
    (∃ (l : A ⟶ R₀) (δ : X ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk l (Pr.i ≫ Θx.hom ≫ (D.ψ ≫ D.t) ≫ Pt.r) δ ∈ distTriang D[W.X]) ∧
    (∃ (a : A ⟶ complexDual U) (δ : X ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk a (complexDualMap M.r ≫ (D.ψ ≫ D.t) ≫ Pt.r) δ ∈ distTriang D[W.X]) ∧
    (∀ l, emb l = i → Nonempty ((dmStackDerivedPullback w.left hF hQ.1).obj
      (W₁.summand (Multiplicative.ofAdd l)) ≅ A)) ∧
    (i ∉ Set.range emb → IsZero A) ∧
    ∀ q : GeometricPoint W.X, Rk(hQ.1,q,X) = rk i := by
  intro z₁
  classical
  by_cases h : ∃ (W : StackOver base) (hQ : IsSeparatedDMFiniteType W)
    (_ : GeometricPoint W.X) (x : StackOver.Hom W M(Y,k,Δ)) (w : StackOver.Hom W (OnBase F))
    (c₁ : (w.left ≫ i₀ : St W.X ⟶ St M(Y,k,Δ).X) ≅ x.left)
    (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p)),
    bigJFixed_series_active P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w.left c₁
      (w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))) e₁ e₂ e₃ Θ
  swap
  · exact ⟨fun _ => 0,fun {W} hQ gp x O w c₁ v act' => (h ⟨W,hQ,gp,x,w,c₁,v,act'⟩).elim⟩
  obtain ⟨W',hQ',q',x',w',c',v',act'⟩ := h
  obtain ⟨O'⟩ := nonempty_relativeDmCotangentPresentation W' hQ'.1
  obtain ⟨_,_,_,_,D',_,-,-,-,-,-,-,hP',-,wt⟩ := bigJFixed_series_total P μ hQ' x' A₀ φ₀ pt hT act α v' J r a
    tr out F hF i₀ w' c' e₁ e₂ e₃ Θ hK O' z hz τ emb he act' W₁
  choose A' R' X' U' Pr' Pt' M' hd' hs' hy' hc' t₁' t₂' h₁' m₁' h₂' m₂' using wt
  refine ⟨fun i => Rk(hQ'.1,q',(X' i)),fun {W} hQ gp x O w c₁ v actv => ?_⟩
  obtain ⟨d,s,ev,Θx,D,y,hs,orb,mod,tri,hy,-,hP,perf,wt⟩ := bigJFixed_series_total P μ hQ x A₀ φ₀ pt hT act α
    v J r a tr out F hF i₀ w c₁ e₁ e₂ e₃ Θ hK O z hz τ emb he actv W₁
  refine ⟨_,s,ev,D,y,_,d,Θx,⟨_,orb,mod⟩,hs,tri,hy,hP,perf,fun i => ?_⟩
  obtain ⟨A,R₀,X,U,Pr,Pt,M,p₁,p₂,p₃,p₄,⟨l,δ,t₁⟩,t₂,h₁,m₁,h₂,m₂⟩ := wt i
  refine ⟨A,R₀,X,U,Pr,Pt,M,p₁,p₂,p₃,p₄,⟨l,δ,t₁⟩,t₂,h₁,m₁,fun q => ?_⟩
  obtain ⟨l',δ',t'⟩ := t₁' i
  exact bigJFixed_series_cone hQ.1 hQ'.1 hF w.left w'.left q q' emb i
    (fun l => W₁.summand (Multiplicative.ofAdd l))
    (fun l => (mkSplitTorusWeightSummandsObjData 1 F hF _ e₂).summand (Multiplicative.ofAdd l)) hA hR
    Pt hP (Pt' i) hP' h₁ m₁ h₂ m₂ (h₁' i) (m₁' i) (h₂' i) (m₂' i) t₁ t'

end HodgeAtoms.Stack
