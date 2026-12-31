module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_projections
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_criterion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_local
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.double_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.bundle_dual
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.frame_pair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.sieve
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.points

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open HomologicalComplex DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Transport along an equality of total spaces commutes with inverse images of closed substacks. -/
theorem cast_closedSubstack_inverseImage {S : Scheme.{0}} {V V' A : StackOver S} (h : V = V')
    (q : StackOver.Hom V A) (C : ClosedSubstack A.X) :
    cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y)) h) (C.inverseImage q.left) =
      C.inverseImage (h ▸ q).left := by
  subst h
  rfl

/-- A conormal frame does not change when the cotangent presentation is replaced by an equal one. -/
theorem isConormalFrame_presentation_congr {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) {A A' : RelativeDmCotangentPresentation f}
    (h : A' = A) {Y Y₀ : DifferentialStackModules X} (d : Y ⟶ Y₀)
    (ψ : Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶ A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (c : RelativeConeEmbeddingChart f) {n : ℕ} (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op c.point)) :
    IsConormalFrame hX hS A' d
        (ψ ≫ eqToHom (congrArg (fun R => R.cotangentObject hX hS) h.symm)) N e c w s ↔
      IsConormalFrame hX hS A d ψ N e c w s := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- **The cone of an obstruction theory with an extra bundle.** Let the complex of `E'` be the sum of
the complex of `E` with a finite locally free module `P` in degree `-1`, with the arrow of `E` on the first
summand and zero on the second, and let `N` be a bundle dual to `P`. Let `C` be the closed substack of the
total space of the bundle of `E` cut out by the equations of the cone of `E`. Then there is a cone
realizing the arrow of `E'` whose preimage in the total space of the sum of the bundle with `N` is the
image of `C` under the inclusion with zero second component. -/
theorem exists_zeroSection_cone
    {k : Type} [Field k] {W B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hB : SmoothAlgebraicStackOfDimension B b)
    (q : StackOver.Hom W B) {t₁ t₀ c : ℕ}
    (E E' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE' : E'.ConeHypotheses hW hB q (t₁ + c) t₀)
    {M₁ M₀ N : StackFiniteLocallyFreeModule W.X} (δ : M₀.carrier ⟶ M₁.carrier)
    (T : GlobalTwoTermPresentation W.X hW.1 (Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale M₀) ≅ T.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale M₁) ≅ T.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
      b₀.hom ≫ (MonoidalClosed.pre T.differential).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing W.X.toSchPseudofunctor))))
    (P : DifferentialStackModules W.X)
    (hP : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing W.X.toSchPseudofunctor)) P)
    (g : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.dual)
    (hp : E'.presentation = E.presentation)
    (α : Q.obj E'.resolution ≅ Q.obj E.resolution ⊞ (dmDegreeZero P)⟦(1 : ℤ)⟧)
    (hα : E'.morphism = α.hom ≫ biprod.desc E.morphism 0 ≫
        eqToHom (congrArg (fun R => R.cotangentObject hW.1 hB.1) hp.symm))
    (δ' : M₀.carrier ⟶ (stackFiniteLocallyFree_biprod M₁ N).carrier)
    (h1 : δ' ≫ stackFiniteLocallyFree_biprod_fst M₁ N = δ)
    (h2 : δ' ≫ stackFiniteLocallyFree_biprod_snd M₁ N = 0)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 t₁ M₁)
    (VN : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 c N)
    (V₁' : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 (t₁ + c)
      (stackFiniteLocallyFree_biprod M₁ N))
    (hs₁ : ∀ {Y : StackInGroupoids.{0}} (f : Y.toSchPseudofunctor ⟶ V₁.total.toSchPseudofunctor)
      (y : Y.toSchPseudofunctor.CoGrothendieck),
      HEq (V₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)))
        (cartesianBundleSectionStack_sec (bundleSectionSheaf W.X M₁) f y))
    (hsN : ∀ {Y : StackInGroupoids.{0}} (f : Y.toSchPseudofunctor ⟶ VN.total.toSchPseudofunctor)
      (y : Y.toSchPseudofunctor.CoGrothendieck),
      HEq (VN.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)))
        (cartesianBundleSectionStack_sec (bundleSectionSheaf W.X N) f y))
    (Q' : BehrendFantechiQuotientPart W hW.1 M₀ (stackFiniteLocallyFree_biprod M₁ N) δ' V₁')
    (hQ' : Q'.ambient.toBase = Q'.ambientProj.vcomp W.toBase)
    (z : StackOver.Hom (bundleTotalSpace hW.1 V₁) (bundleTotalSpace hW.1 V₁'))
    (e₁ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (bundleTotalSpace hW.1 V₁).X.toSchPseudofunctor)
      (G := (bundleTotalSpace hW.1 V₁).X.toSchPseudofunctor))
      (z.left.vcomp (sectionProductFst (V₁ := V₁) (V₁₂ := V₁') hW).left)
      (𝟙 (bundleTotalSpace hW.1 V₁).X.toSchPseudofunctor)))
    (e₂ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (bundleTotalSpace hW.1 V₁).X.toSchPseudofunctor)
      (G := (bundleTotalSpace hW.1 VN).X.toSchPseudofunctor))
      (z.left.vcomp (sectionProductSnd (V₂ := VN) (V₁₂ := V₁') hW).left)
      ((bundleProj hW.1 V₁).left.vcomp VN.zero)))
    (sq : IsTwoCartesian (bundleProj hW.1 V₁).left z.left VN.zero
      (sectionProductSnd (V₂ := VN) (V₁₂ := V₁') hW).left)
    (C : ClosedSubstack (bundleTotalSpace hW.1 V₁).X)
    (hC : ∀ (Good : ∀ (c : RelativeConeEmbeddingChart q.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hW.1 hB.1 E.presentation T.differential
          (T.iso.hom ≫ E.morphism) M₁ b₁ c w s)
        (_ : ∀ x : W.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧
            Nonempty (restrictPoint x f ⟶ c.point))
        (y : V₁.total.toSchPseudofunctor.CoGrothendieck),
        C.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve δ Good ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y) (V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base) :
    ∃ cone' : PresentationCompatibleClosedSubconeStack W Q'.ambient.X,
      cone'.p = Q'.ambientProj ∧
      BfConeRealizesObstructionArrow.{0, 0} hW.1 hB.1 q E' cone' V₁'
        (Q'.bundleEq ▸ Q'.quotient).left ∧
      let C' : ClosedSubstack (bundleTotalSpace hW.1 V₁').X :=
        cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y)) Q'.bundleEq)
          (cone'.subcone.inverseImage Q'.quotient.left)
      C'.inverseImage z.left = C ∧
      ∀ T y, C'.objects.prop T y → ∃ x, Nonempty ((z.left.app T).toFunctor.obj x ≅ y) := by
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_toEtale_biprod_dual T.differential b₁ g b₀ δ δ' h1 h2 hb
  obtain ⟨j, hj⟩ := exists_double_biprod_iso (W := P) T.differential
  let ι : Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (biprod.desc T.differential 0 : T.neg ⊞ P ⟶ T.zero) (by decide)) ≅ Q.obj E'.resolution :=
    j ≪≫ biprod.mapIso T.iso (Iso.refl _) ≪≫ α.symm
  let ψ := (T.iso.hom ≫ E.morphism) ≫
    eqToHom (congrArg (fun R => R.cotangentObject hW.1 hB.1) hp.symm)
  have hι : ι.hom ≫ E'.morphism = Q.map (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) (biprod.fst : T.neg ⊞ P ⟶ T.neg) (𝟙 T.zero) (by apply biprod.hom_ext' <;> simp)) ≫ ψ := by
    have hd : (biprod.desc E.morphism 0 : Q.obj E.resolution ⊞ (dmDegreeZero P)⟦(1 : ℤ)⟧ ⟶ _) =
        biprod.fst ≫ E.morphism := by
      apply biprod.hom_ext' <;> simp
    rw [hα, hd, ← hj]
    simp only [ι, ψ, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, biprod.mapIso_hom, Iso.refl_hom]
    exact congrArg (fun t => j.hom ≫ t) ((biprod.map_fst_assoc _ _ _).trans (by simp only [Category.assoc]))
  let T' : GlobalTwoTermPresentation W.X hW.1 (Q.obj E'.resolution) :=
    { neg := T.neg ⊞ P, zero := T.zero, differential := biprod.desc T.differential 0
      neg_locallyFree := isFiniteLocallyFree_biprod.{1} (structureSheafCommRing W.X.toSchPseudofunctor) T.neg_locallyFree hP
      zero_locallyFree := T.zero_locallyFree, iso := ι }
  obtain ⟨cone', hp', hreal, crit⟩ := exists_realizedCone_pointCriterion hW hB q E' hE'
    (stackFiniteLocallyFree_biprod M₁ N) M₀ δ' T'.differential T'.neg_locallyFree T'.zero_locallyFree
    T'.iso (T'.iso.hom ≫ E'.morphism) rfl b₀ u hu3 V₁' Q' hQ'
  refine ⟨cone', hp', hreal, ?_⟩
  let Match : ∀ (c : RelativeConeEmbeddingChart q.left) (n n' : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (_ : Fin n → M₁.carrier.val.obj (op c.point))
      (_ : letI := c.isClosedImmersion; Fin n' → Γ(c.i.conormal.obj, ⊤))
      (_ : Fin n' → (stackFiniteLocallyFree_biprod M₁ N).carrier.val.obj (op c.point)), Prop :=
    fun c _ _ w s w' s' => ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (φ : x ⟶ c.point)
      (m : (stackFiniteLocallyFree_biprod M₁ N).carrier.val.obj (op x)),
      ConePointEquationAt c w' δ' s' φ m ↔
        ConePointEquationAt c w δ s φ ((stackFiniteLocallyFree_biprod_fst M₁ N).val.app (op x) m) ∧
          (stackFiniteLocallyFree_biprod_snd M₁ N).val.app (op x) m = 0
  let Good : ∀ (c : RelativeConeEmbeddingChart q.left) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop :=
    fun c n w s => IsConormalFrame hW.1 hB.1 E.presentation T.differential
        (T.iso.hom ≫ E.morphism) M₁ b₁ c w s ∧
      ∃ n' w' s', IsConormalFrame hW.1 hB.1 E'.presentation T'.differential
        (T'.iso.hom ≫ E'.morphism) _ u c w' s' ∧ Match c n n' w s w' s'
  let Good' : ∀ (c : RelativeConeEmbeddingChart q.left) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (_ : Fin n → (stackFiniteLocallyFree_biprod M₁ N).carrier.val.obj (op c.point)), Prop :=
    fun c n' w' s' => IsConormalFrame hW.1 hB.1 E'.presentation T'.differential
        (T'.iso.hom ≫ E'.morphism) _ u c w' s' ∧
      ∃ n w s, IsConormalFrame hW.1 hB.1 E.presentation T.differential
        (T.iso.hom ≫ E.morphism) M₁ b₁ c w s ∧ Match c n n' w s w' s'
  have cover : ∀ x : W.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃Z : Scheme.{0}⦄ (f : Z ⟶ x.base), R f → ∃ c n w s n' w' s',
        IsConormalFrame hW.1 hB.1 E.presentation T.differential (T.iso.hom ≫ E.morphism) M₁ b₁ c w s ∧
        IsConormalFrame hW.1 hB.1 E'.presentation T'.differential (T'.iso.hom ≫ E'.morphism) _ u c w' s' ∧
        Match c n n' w s w' s' ∧ Nonempty (restrictPoint x f ⟶ c.point) := by
    intro x
    obtain ⟨R, hR, hR'⟩ := exists_isConormalFrame hW.1 hB.1
      (fun T' t => ((sliceModel_baseChange q.left (Over.w q) hW.1 hW.2.2 hB.1).1 T' t).2)
      E'.presentation T' E'.morphism (stackFiniteLocallyFree_biprod M₁ N) u x
    refine ⟨R, hR, fun Z f hf => ?_⟩
    obtain ⟨c, n₀, w₀, s₀, h₀, hx⟩ := hR' f hf
    obtain ⟨n, w, s, n', w', s', hf₁, hf₂, hm⟩ := exists_conormalFrame_pair hW.1 hB.1 E'.presentation
      T.differential ψ b₁ g u hu1 hu2 δ δ' h1 h2 (ι.hom ≫ E'.morphism) hι c w₀ s₀ h₀
    exact ⟨c, n, w, s, n', w', s', (isConormalFrame_presentation_congr hW.1 hB.1 hp _ _ _ _ _ _ _).mp hf₁,
      hf₂, hm, hx⟩
  have hC₁ := hC Good (fun _ _ _ _ h => h.1) (fun x => by
    obtain ⟨R, hR, hR'⟩ := cover x
    refine ⟨R, hR, fun Z f hf => ?_⟩
    obtain ⟨c, n, w, s, n', w', s', hf₁, hf₂, hm, hx⟩ := hR' f hf
    exact ⟨c, n, w, s, ⟨hf₁, n', w', s', hf₂, hm⟩, hx⟩)
  have hC₂ := crit Good' (fun _ _ _ _ h => h.1) (fun x => by
    obtain ⟨R, hR, hR'⟩ := cover x
    refine ⟨R, hR, fun Z f hf => ?_⟩
    obtain ⟨c, n, w, s, n', w', s', hf₁, hf₂, hm, hx⟩ := hR' f hf
    exact ⟨c, n', w', s', ⟨hf₂, n, w, s, hf₁, hm⟩, hx⟩)
  dsimp only
  rw [cast_closedSubstack_inverseImage]
  exact closedSubstack_zeroSection hW V₁ VN V₁' hs₁ hsN z e₁ e₂ sq C _
    (fun x m => conePointSieve δ Good x m ∈ Scheme.fppfTopology x.base)
    (fun x m => conePointSieve δ' Good' x m ∈ Scheme.fppfTopology x.base)
    (fun x m => conePointSieve_biprod_iff
      (fun c n' w' s' h => by
        obtain ⟨hf₂, n, w, s, hf₁, hm⟩ := h
        exact ⟨n, w, s, ⟨hf₁, n', w', s', hf₂, hm⟩, hm⟩)
      (fun c n w s h => by
        obtain ⟨hf₁, n', w', s', hf₂, hm⟩ := h
        exact ⟨n', w', s', ⟨hf₂, n, w, s, hf₁, hm⟩, hm⟩) x m)
    hC₁ hC₂
  exact Q'.bundleEq

end HodgeAtoms
