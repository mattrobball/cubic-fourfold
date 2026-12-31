module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_active
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.mkSplitTorusWeightSummandsObjData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_model_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.total_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_theory_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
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

/-- The image of a projector under a functor, transported along an isomorphism, is the projector of
the image of its summand. -/
theorem bigJFixed_projector_transport {C C' : Type*} [Category* C] [Category* C'] (H : C ⥤ C') {S T : C}
    (R : Retract S T) {T' : C'} (e : H.obj T ≅ T') (p : T ⟶ T) (h : R.r ≫ R.i = p) :
    e.inv ≫ H.map p ≫ e.hom = (e.inv ≫ H.map R.r) ≫ H.map R.i ≫ e.hom := by
  rw [← h,CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]

/-- One torus point of the total curve at any test: the based piece with its operators, its summands
at the trivial character and the rank of the domain summand, which does not depend on the test. The
same summands form the fixed triangle for every perfect obstruction theory of the test whose complex
is the weight zero summand of the pulled back absolute theory with the induced map. -/
theorem bigJFixed_total_piece [ConnectedSpace (StackPoints (OnBase F).X)]
    (hK : IsBundleComplex K)
    (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (hz : ∀ χ : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial base χ) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ χ 0))
    (τ : Torus ⟶ Torus) (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ))
    (he : ∀ i, τ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (Finsupp.embDomain
        (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (Finsupp.embDomain
        (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-(emb i))))
    (hA : ∀ l : Fin 1 →₀ ℤ, PerfectAmplitudeComplex (OnBase F).X hF
      ((mkSplitTorusWeightSummandsObjData 1 F hF _ e₁).summand (Multiplicative.ofAdd l)))
    (hR : ∀ l : Fin 1 →₀ ℤ, PerfectAmplitudeComplex (OnBase F).X hF
      ((mkSplitTorusWeightSummandsObjData 1 F hF _ e₂).summand (Multiplicative.ofAdd l))) :
  let z₁ := z ≫ (((Iso₀).hom.hom.hom ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom)
  ∃ rk₀ : ℤ, ∀ {W : StackOver base} (hQ : IsSeparatedDMFiniteType W)
    (x : StackOver.Hom W M(Y,k,Δ))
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
    (y : D.P ⟶ D.P) (Y₀ X₀ : D[W.X]) (Pf : Retract Y₀ B) (Pt : Retract X₀ D.P),
  (∃ ew, bigJFixed_cartesian_orbit hQ (complexDual K) pt hT act α x P μ v B s ev ew ∧
    bigJFixed_based_model hQ A₀ φ₀ P x ew v D.t D.l D.ψ O D.p D.m) ∧
  Triangle.mk D.p D.t D.m ∈ distTriang D[W.X] ∧
  complexDualMap s ≫ D.ψ = D.ψ ≫ D.l ∧
  (D.p ≫ D.l = D.p ∧ D.t ≫ y = D.l ≫ D.t ∧ y ≫ D.m = D.m) ∧
  Epi ((homologyFunctor (DifferentialStackModules W.X) 0).map D.t) ∧
  PerfectAmplitudeComplex W.X hQ.1 D.P ∧
  (∃ K : (etaleLocallyPerfect W.X.toSchPseudofunctor).FullSubcategory,
    Nonempty (B ≅ (etaleDerivedModuleEquivalence W.X hQ.1).functor.obj K.obj.obj)) ∧
  bigJFixed_spectral_retract (s - sI 0 B) Pf ∧
  bigJFixed_spectral_retract ((fun v : D.P ⟶ D.P => v ≫ v)^[2] (y - sI 0 D.P)) Pt ∧
  (∀ q : GeometricPoint W.X, Rk(hQ.1,q,X₀) = rk₀) ∧
  ∀ {pF : St W.X ⟶ St (schemeStack base)}
    (E : RelativePerfectObstructionTheory pF hQ.1 (SDM base).isAlgebraicStack)
    (Rt : Retract (C := D[W.X]) (DerivedCategory.Q.obj E.resolution)
      ((dmStackDerivedPullback x.left P.theory.hM hQ.1).obj N))
    (_ : Rt.r ≫ Rt.i =
      ((dmEtaleDerivedTriangleComparison i₀ w.left x.left c₁ hF P.theory.hM hQ.1).app N).inv ≫
        (dmStackDerivedPullback w.left hF hQ.1).map (derivedWeightProjector 1 F hF _ e₁ 1) ≫
        ((dmEtaleDerivedTriangleComparison i₀ w.left x.left c₁ hF P.theory.hM hQ.1).app N).hom)
    (wF : (x.left ≫ M(Y,k,Δ).toBase : St W.X ⟶ St (schemeStack base)) ≅ pF ≫ 𝟙 (St (schemeStack base)))
    (_ : E.morphism = Rt.i ≫ (dmStackDerivedPullback x.left P.theory.hM hQ.1).map r ≫
      (RelativeDmCotangentDescent P.theory.hM hQ.1 (SDM base).isAlgebraicStack
        (SDM base).isAlgebraicStack M(Y,k,Δ).toBase pF x.left (𝟙 _) wF J E.presentation).val),
    ∃ (β : DerivedCategory.Q.obj E.resolution ⟶ complexDual Y₀)
      (δ : X₀ ⟶ (DerivedCategory.Q.obj E.resolution)⟦(1 : ℤ)⟧)
      (φ' : DerivedCategory.Q.obj E.resolution ⟶ O.cotangentObject hQ.1 (SDM base).isAlgebraicStack),
      Triangle.mk β (complexDualMap Pf.r ≫ (D.ψ ≫ D.t) ≫ Pt.r) δ ∈ distTriang D[W.X] ∧
      β ≫ complexDualMap Pf.r ≫ D.ψ = φ' ≫ D.p ∧
      δ ≫ φ'⟦(1 : ℤ)⟧' = Pt.i ≫ D.m ∧
      IsIso ((DerivedCategory.homologyFunctor _ 0).map φ') ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ') := by
  intro z₁
  classical
  let W₁ := mkSplitTorusWeightSummandsObjData 1 F hF ((dmStackDerivedPullback i₀ P.theory.hM hF).obj N) e₁
  let W₂ := mkSplitTorusWeightSummandsObjData 1 F hF ((dmStackDerivedPullback i₀ P.theory.hM hF).obj
    (DerivedCategory.Q.obj P.theory.pot.resolution)) e₂
  have base₀ : ∃ rk₀ : ℤ, ∀ {W : StackOver base} (hQ : IsSeparatedDMFiniteType W) (q : GeometricPoint W.X)
      (x : StackOver.Hom W M(Y,k,Δ)) (w : StackOver.Hom W (OnBase F))
      (c₁ : (w.left ≫ i₀ : St W.X ⟶ St M(Y,k,Δ).X) ≅ x.left)
      (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p)),
      bigJFixed_series_active P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w.left c₁
        (w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))) e₁ e₂ e₃ Θ →
      ∀ {A R₀ X T : D[W.X]} (Pt : Retract X T) (_ : PerfectAmplitudeComplex W.X hQ.1 T)
        (_ : ∀ l, emb l = 0 → Nonempty ((dmStackDerivedPullback w.left hF hQ.1).obj
          (W₁.summand (Multiplicative.ofAdd l)) ≅ A)) (_ : 0 ∉ Set.range emb → IsZero A)
        (_ : ∀ l, emb l = 0 → Nonempty ((dmStackDerivedPullback w.left hF hQ.1).obj
          (W₂.summand (Multiplicative.ofAdd l)) ≅ R₀)) (_ : 0 ∉ Set.range emb → IsZero R₀)
        {f : A ⟶ R₀} {g : R₀ ⟶ X} {δ : X ⟶ A⟦(1 : ℤ)⟧} (_ : Triangle.mk f g δ ∈ distTriang D[W.X]),
        Rk(hQ.1,q,X) = rk₀ := by
    by_cases h : ∃ (W : StackOver base) (hQ : IsSeparatedDMFiniteType W)
      (_ : GeometricPoint W.X) (x : StackOver.Hom W M(Y,k,Δ)) (w : StackOver.Hom W (OnBase F))
      (c₁ : (w.left ≫ i₀ : St W.X ⟶ St M(Y,k,Δ).X) ≅ x.left)
      (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p)),
      bigJFixed_series_active P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w.left c₁
        (w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))) e₁ e₂ e₃ Θ
    swap
    · exact ⟨0,fun {W} hQ gp x w c₁ v act' => (h ⟨W,hQ,gp,x,w,c₁,v,act'⟩).elim⟩
    obtain ⟨W',hQ',q',x',w',c',v',act'⟩ := h
    obtain ⟨O'⟩ := nonempty_relativeDmCotangentPresentation W' hQ'.1
    obtain ⟨_,_,_,_,D',_,-,-,-,-,-,-,hP',-,wt⟩ := bigJFixed_series_total P μ hQ' x' A₀ φ₀ pt hT act α v' J r a
      tr out F hF i₀ w' c' e₁ e₂ e₃ Θ hK O' z hz τ emb he act' W₁
    obtain ⟨A',R',X',U',Pr',Pt',M',-,-,-,-,⟨l',δ',t'⟩,-,h₁',m₁',h₂',m₂'⟩ := wt 0
    exact ⟨Rk(hQ'.1,q',X'),fun {W} hQ q x w c₁ v _ {A R₀ X T} Pt hP h₁ m₁ h₂ m₂ {f g δ} t =>
      bigJFixed_series_cone hQ.1 hQ'.1 hF w.left w'.left q q' emb 0
        (fun l => W₁.summand (Multiplicative.ofAdd l)) (fun l => W₂.summand (Multiplicative.ofAdd l)) hA hR
        Pt hP Pt' hP' h₁ m₁ h₂ m₂ h₁' m₁' h₂' m₂' t t'⟩
  obtain ⟨rk₀,hrk⟩ := base₀
  refine ⟨rk₀,fun {W} hQ x O w c₁ v => ?_⟩
  intro g₁ h sI
  obtain ⟨u,d,t,s,ev,Θx,D,y,c,j,φ,-,h₂,orb,mod,h₅,⟨h₆,h₇,h₈⟩,h₉,h₁₀,h₁₁,t₁,t₂,t₃,-,hφ⟩ :=
    bigJFixed_series_model_fixed P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w.left c₁ g₁ e₁ e₂ e₃ Θ h O
  have tri := bigJFixed_based_triangle (hm := mod) ..
  have perf := bigJFixed_sections_perfect P hQ.1 x.left hK
  have hP := bigJFixed_based_perfect (hm := mod) ..
  obtain ⟨A,R₀,X,P₁,P₂,P₄,q₁,sm,hit,miss,hit₂,miss₂⟩ := bigJFixed_series_packet P.theory.hM F hF i₀ hQ.1 w
    x.left c₁ z hz τ emb he e₁ e₂ e₃ W₁ W₂ u d t y _ c j Θx D.ψ D.t h₁₁ t₁ t₂ t₃ 0
  obtain ⟨U,M,hM,hT',-⟩ := bigJFixed_series_side hQ.1 perf Θx P₂ d s _ h₂ P₄ P₁ _ c j D.ψ D.t y sm
  obtain ⟨-,-,-,δ₀,tr₂,-⟩ := (bigJFixed_series_summand_iff ..).mp sm
  refine ⟨_,s,ev,D,y,U,X,M,P₄,⟨_,orb,mod⟩,tri,h₅,⟨h₆,h₇,h₈⟩,bigJFixed_series_epi hQ O tri,hP,perf,hM,hT',
    fun q => hrk hQ q x w c₁ v h P₄ hP hit miss hit₂ miss₂ tr₂,?_⟩
  intro pF E Rt hRt wF hE
  let σ := dmMonomialEndo g₁ (1 : TauCeti.SplitTorus.characterGroup (Fin 1))
  let BA : D[W.X] := (dmStackDerivedPullback x.left P.theory.hM hQ.1).obj
    ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K)))
  have hone : ∀ X : D[W.X], derivedUnitAction (Z := W.X) σ X = 𝟙 X := fun X =>
    bigJFixed_character_zero g₁ X
  have hsI : ∀ X : D[W.X], sI 0 X = 𝟙 X := fun X => bigJFixed_character_zero _ X
  have wO : (x.left ≫ M(Y,k,Δ).toBase : St W.X ⟶ St (schemeStack base)) ≅
      W.toBase ≫ 𝟙 (St (schemeStack base)) :=
    eqToIso ((Over.w x).trans (Category.comp_id _).symm)
  have hR' := bigJFixed_spectral_of_projector (R := Rt) (by exact hRt.trans (bigJFixed_projector_transport
      (dmStackDerivedPullback w.left hF hQ.1) (W₁.split 1)
      ((dmEtaleDerivedTriangleComparison i₀ w.left x.left c₁ hF P.theory.hM hQ.1).app N) _ (W₁.split_r_i 1)))
    ((bigJFixed_series_torus_iff ..).mp t₁ 1 (mkSplitTorusWeightSummandsObjData 1 F hF _ e₁))
  obtain ⟨β,δ,tri',q₂,q₃⟩ := bigJFixed_fixed_triangle h₁₁ s h₂ σ hone Rt M _ P₄ hR'
    ((congrArg (fun q : BA ⟶ BA => bigJFixed_spectral_retract ((show BA ⟶ BA from s) - q) M)
      ((hsI BA).trans (hone BA).symm)).mp hM)
    ((bigJFixed_series_torus_iff ..).mp t₃ 1 (mkSplitTorusWeightSummandsObjData 1 F hF _ e₃))
    ((congrArg (fun q : D.P ⟶ D.P => bigJFixed_spectral_retract
      ((fun v : D.P ⟶ D.P => v ≫ v)^[2] (y - q)) P₄) ((hsI D.P).trans (hone D.P).symm)).mp hT') φ D.p D.m h₉ h₁₀ h₈
  obtain ⟨-,-,i₁,i₂⟩ := bigJFixed_fixed_theory_arrow P.theory.hM hQ.1 (SDM base).isAlgebraicStack x.left J E O r
    hR' hR' wF wO hE
  have e := (congrArg (fun f : (dmStackDerivedPullback x.left P.theory.hM hQ.1).obj N ⟶
    O.cotangentObject hQ.1 (SDM base).isAlgebraicStack => Rt.i ≫ f) (hφ wO)).symm
  exact ⟨β,δ,Rt.i ≫ φ,tri',q₂,q₃,
    (congrArg (fun q => IsIso ((DerivedCategory.homologyFunctor _ 0).map q)) e).mp i₁,
    (congrArg (fun q => Epi ((DerivedCategory.homologyFunctor _ (-1)).map q)) e).mp i₂⟩

end HodgeAtoms.Stack
