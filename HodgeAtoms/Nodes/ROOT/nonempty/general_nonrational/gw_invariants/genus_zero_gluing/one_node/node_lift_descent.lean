module
public import Mathlib.Basic.Complex.Basic

public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.closed_quotient
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import StacksFrontier.AlgebraicGeometry.Spaces.BlowupSecondCentreChart
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x

theorem nodalClosedTest {X Z : StackInGroupoids.{0}} {U V : Scheme.{0}}
    {i : StackInGroupoids.Hom Z X} {p : StackInGroupoids.Hom (schemeStack U) X}
    {j : StackInGroupoids.Hom (schemeStack V) Z} {k : V ⟶ U}
    (sq : IsTwoCartesian j (schemeStackMap k) i p) {T : Scheme.{0}} (a : T ⟶ U) :
    (∃ y : Z.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (val(i,T,y) ≅ val(p,T,⟨⟨a⟩⟩))) ↔
      ∃ b : T ⟶ V, b ≫ k = a := by
  rw [IsTwoCartesian_essImage_iff sq T ⟨⟨a⟩⟩]
  constructor
  · rintro ⟨⟨⟨b⟩⟩, ⟨z⟩⟩
    exact ⟨b, Discrete.eq_of_hom (show Discrete.mk (b ≫ k) ⟶ Discrete.mk a from z.hom)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨⟨⟨b⟩⟩, ⟨Iso.refl _⟩⟩

theorem nodalLift_of_geometric {P : StackOver (Spec (.of ℂ))}
    {X Z : StackInGroupoids.{0}} (i : StackInGroupoids.Hom Z X) (hi : IsClosedImmersion i)
    (f : StackInGroupoids.Hom P.X X) (sm : IsSmoothOver P)
    (geo : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (x : P.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      ∃ y : Z.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩,
        Nonempty (val(i,Spec (.of K),y) ≅ val(f,Spec (.of K),x)))
    (S : Scheme.{0}) (x : P.X.toSchPseudofunctor.obj ⟨op S⟩) :
    ∃ y : Z.toSchPseudofunctor.obj ⟨op S⟩, Nonempty (val(i,S,y) ≅ val(f,S,x)) := by
  obtain ⟨A, hA⟩ := sm
  have : IsReduced A.U := isReduced_of_smooth (P.atlasStr A)
  obtain ⟨V, k, j, hk, sq⟩ := exists_scheme_closed_chart i hi (A.map.vcomp f)
  have : Surjective k := by
    constructor
    intro u
    obtain ⟨K, hK, hK', a, ha⟩ := exists_geometric_lift u
    obtain ⟨b, hb⟩ := (nodalClosedTest sq a).mp (geo K val(A.map,Spec (.of K),⟨⟨a⟩⟩))
    exact ⟨b (IsLocalRing.closedPoint K), by rw [← hb] at ha; exact ha⟩
  have : IsIso k := isIso_of_isClosedImmersion_of_surjective k
  obtain ⟨_, t, ⟨ht⟩⟩ := exists_schemeOverStack_hom (Q := P) x
  obtain ⟨W, l, m, hl, sl⟩ := exists_scheme_closed_chart i hi (t.left.vcomp f)
  obtain ⟨R, π, he, hs⟩ := SmoothAtlas.atlasPullback_smooth_surj_etale_presentation P.X A t.left
  let e := yoneda.preimage (π.a ≫ R.toBase)
  let a := yoneda.preimage (π.a ≫ R.toSource)
  obtain ⟨c⟩ := nonempty_spaceRep_presentation_iso A.map t.left R π
  have h : val(t.left,π.U,⟨⟨e⟩⟩) ≅ val(A.map,π.U,⟨⟨a⟩⟩) := by
    have ce := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨op π.U⟩)).app
      (show ULift.{1} (Discrete (π.U ⟶ π.U)) from ⟨⟨𝟙 π.U⟩⟩)
    change val(t.left,π.U,⟨⟨𝟙 π.U ≫ e⟩⟩) ≅ val(A.map,π.U,⟨⟨𝟙 π.U ≫ a⟩⟩) at ce
    simpa only [Category.id_comp] using ce
  obtain ⟨z, ⟨hz⟩⟩ := (nodalClosedTest sq a).mpr ⟨a ≫ inv k, by simp⟩
  obtain ⟨b, hb⟩ := (nodalClosedTest sl e).mp
    ⟨z, ⟨hz ≪≫ (f.app ⟨op π.U⟩).toFunctor.mapIso h.symm⟩⟩
  have hker : l.ker = ⊥ := by
    apply bot_unique
    have he' : Smooth e := he
    have hs' : Surjective e := hs
    have hle := b.le_ker_comp l
    rw [hb] at hle
    exact hle.trans_eq (Stacks.AlgebraicGeometry.Scheme.Hom.ker_eq_bot_of_flat_of_surjective e)
  have : IsIso l := AlgebraicGeometry.IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  obtain ⟨y, ⟨hy⟩⟩ := (nodalClosedTest sl (𝟙 S)).mpr ⟨inv l, IsIso.inv_hom_id _⟩
  exact ⟨y, ⟨hy ≪≫ (f.app ⟨op S⟩).toFunctor.mapIso ht⟩⟩

end HodgeAtoms.Stack
