module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.free_atlas
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.atlas_cover
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.descent
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
  {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
  {F : StackOver (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType F}
  {w : StackOver.Hom F M} {s : ℕ} {N : StackFiniteLocallyFreeModule F.X}
  (G : NormalConeEmbeddingInBundle w hF s (stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N))

/-- Membership in the closed image can be tested on affine schemes over an
étale chart trivializing the bundle on the ambient stack, retaining a representative of the centre point. -/
theorem coneSpecialization_zeroImageDescentChart
    (z : StackOver.Hom F (bundleTotalSpace hM.1 H.V₁))
    (L : NormalConeEmbeddingInBundle z hF (r₁+s)
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁)
        (stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N))) :
          let pr := mixedConeSpecializationGysin_bundleProjection (H := H) G L.bundle
          (
          ∀ (T : Scheme.{0}) [IsAffine T]
          (b : (G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor.obj ⟨op T⟩)
          (c : L.bundle.total.toSchPseudofunctor.obj ⟨op T⟩),
          Nonempty ((G.embed.left.app ⟨op T⟩).toFunctor.obj b ≅
            (pr.left.app ⟨op T⟩).toFunctor.obj c) →
          ∀ (B : ClosedBaseChangeChart w.left) [IsAffine B.T] [IsAffine B.u.base],
          IsRepresentableWith (HoldsViaSome @Etale) B.t →
          ∀ (j : StackInGroupoids.Hom (schemeStack B.u.base) F.X),
          (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber →
          ∀ {σ : Type} [Fintype σ],
          Module.Basis σ Γ(B.T,⊤) (H.M₁.carrier.val.obj (op (schemePointObject B.t))) →
          ((map G.deformation.zeroProjection.left).obj ⟨T,b⟩ ⟶ B.u) →
          ∃ a : (L.deformation.zero.toStackOver L.deformation.total).X.toSchPseudofunctor.obj ⟨op T⟩,
            Nonempty ((L.embed.left.app ⟨op T⟩).toFunctor.obj a ≅ c)) →
          ∀ (T : Scheme.{0})
          (b : (G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor.obj ⟨op T⟩)
          (c : L.bundle.total.toSchPseudofunctor.obj ⟨op T⟩),
          Nonempty ((G.embed.left.app ⟨op T⟩).toFunctor.obj b ≅
            (pr.left.app ⟨op T⟩).toFunctor.obj c) →
          ∃ a : (L.deformation.zero.toStackOver L.deformation.total).X.toSchPseudofunctor.obj ⟨op T⟩,
            Nonempty ((L.embed.left.app ⟨op T⟩).toFunctor.obj a ≅ c) := by
  intro pr hloc T b c hbc
  obtain ⟨U, hU, t, ht, hsur, ⟨basis⟩⟩ := trivializingAffineAtlas M hM.1 hM.2.2 H.V₁
  obtain ⟨R, i, j₀, hi, cart⟩ := exists_scheme_closed_chart w.left G.deformation.centreClosed t
  obtain ⟨a, ha, term⟩ := cart.exists_terminal_arrow
  have hc : AlgebraicGeometry.IsClosedImmersion (show R ⟶ U from a.base) := ha ▸ hi
  let B : ClosedBaseChangeChart w.left :=
    { T := U, t := t, u := schemePointObject j₀, arrow := a, closed := hc, cartesian := term }
  have hR : IsAffine B.u.base := isAffine_of_isAffineHom i
  let ζ := G.deformation.zeroProjection.left
  let y := (⟨T,b⟩ : (G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor.CoGrothendieck)
  obtain ⟨x, e, he, hs, ⟨k⟩⟩ := exists_etale_cover_to_atlas t ht hsur ((map w.left).obj ((map ζ).obj y))
  let q : x.base ⟶ T := e.base
  have hq : Etale q := he
  let A := x.base.affineCover
  let C : Scheme.Cover.{0,0} Scheme.etalePrecoverage T :=
    Scheme.Cover.mkOfCovers (P := @Etale) A.I₀ A.X (fun j => A.f j ≫ q) (by
      intro p
      obtain ⟨u, hu⟩ := hs.1 p
      obtain ⟨j, v, hv⟩ := A.exists_eq u
      exact ⟨j, v, (congrArg (fun p => q p) hv).trans hu⟩) (fun j => by infer_instance)
  obtain ⟨D, hD⟩ := IntrinsicConeDescent.closedSubstack_etale_descent_effectivity_saturated_image_closed_substack
    L.embed.left L.embedClosed
  suffices goal : D.objects.prop ⟨op T⟩ c by
    rw [hD, saturatedImage_prop] at goal
    exact goal
  apply (IntrinsicConeDescent.ClosedSubstack.prop_iff_of_etaleCover D C c).2
  intro j
  rw [hD, saturatedImage_prop]
  have hC : IsAffine (C.X j) := by
    change IsAffine (x.base.affineCover.X j)
    infer_instance
  let f := C.f j
  let u := Pseudofunctor.CoGrothendieck.cartesianLift b f
  obtain ⟨v, -, -⟩ := StackBigFlatSite.factor_over M.X.toSchPseudofunctor M.X.isGroupoid
    ((map w.left).map ((map ζ).map u)) e (A.f j) rfl
  obtain ⟨l, -, -⟩ := (terminal_arrow_iff a).1 term _ (v ≫ k)
  obtain ⟨ι⟩ := hbc
  exact hloc (C.X j) _ _ ⟨G.embed.left.naturalityObjIso f.op.toLoc b ≪≫
    (G.bundle.total.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso ι ≪≫
    (pr.left.naturalityObjIso f.op.toLoc c).symm⟩ B ht j₀ rfl basis l

/-- Membership in the closed image can be tested on affine schemes over an
étale chart trivializing the bundle on the ambient stack. -/
theorem coneSpecialization_zeroImageDescent
    (z : StackOver.Hom F (bundleTotalSpace hM.1 H.V₁))
    (L : NormalConeEmbeddingInBundle z hF (r₁+s)
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁)
        (stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N))) :
          let pr := mixedConeSpecializationGysin_bundleProjection (H := H) G L.bundle
          (
          ∀ (T : Scheme.{0}) [IsAffine T]
          (b : (G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor.obj ⟨op T⟩)
          (c : L.bundle.total.toSchPseudofunctor.obj ⟨op T⟩),
          Nonempty ((G.embed.left.app ⟨op T⟩).toFunctor.obj b ≅
            (pr.left.app ⟨op T⟩).toFunctor.obj c) →
          ∀ (B : ClosedBaseChangeChart w.left) [IsAffine B.T] [IsAffine B.u.base],
          IsRepresentableWith (HoldsViaSome @Etale) B.t →
          ∀ {σ : Type} [Fintype σ],
          Module.Basis σ Γ(B.T,⊤) (H.M₁.carrier.val.obj (op (schemePointObject B.t))) →
          ((map G.deformation.zeroProjection.left).obj ⟨T,b⟩ ⟶ B.u) →
          ∃ a : (L.deformation.zero.toStackOver L.deformation.total).X.toSchPseudofunctor.obj ⟨op T⟩,
            Nonempty ((L.embed.left.app ⟨op T⟩).toFunctor.obj a ≅ c)) →
          ∀ (T : Scheme.{0})
          (b : (G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor.obj ⟨op T⟩)
          (c : L.bundle.total.toSchPseudofunctor.obj ⟨op T⟩),
          Nonempty ((G.embed.left.app ⟨op T⟩).toFunctor.obj b ≅
            (pr.left.app ⟨op T⟩).toFunctor.obj c) →
          ∃ a : (L.deformation.zero.toStackOver L.deformation.total).X.toSchPseudofunctor.obj ⟨op T⟩,
            Nonempty ((L.embed.left.app ⟨op T⟩).toFunctor.obj a ≅ c) := by
  intro pr hloc
  apply coneSpecialization_zeroImageDescentChart H G z L
  intro T hT b c hbc B hB hu ht j hj σ hσ basis l
  exact hloc T b c hbc B ht basis l
end HodgeAtoms
