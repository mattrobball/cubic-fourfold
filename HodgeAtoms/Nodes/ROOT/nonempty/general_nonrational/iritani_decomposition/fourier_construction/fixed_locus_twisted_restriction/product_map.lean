module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_section
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- A pair of scheme evaluations on a stack gives a map to their product
over the base. Both node coordinates are recovered on every test scheme. -/
theorem bigJFixed_product_map {S : Scheme.{u}} {L R T : Over S} {P : StackOver S}
    (x : StackOver.Hom (schemeOverStack T) (schemeOverStack L))
    (y : StackOver.Hom (schemeOverStack T) (schemeOverStack R))
    (h : IsTwoCartesian x.left y.left (schemeOverStack L).toBase (schemeOverStack R).toBase)
    (p : T ⟶ L) (q : T ⟶ R) (hx : x.left = schemeStackMap p.left)
    (hy : y.left = schemeStackMap q.left)
    (f : StackOver.Hom P (schemeOverStack L)) (g : StackOver.Hom P (schemeOverStack R)) :
    ∃ t : StackOver.Hom P (schemeOverStack T),
      Nonempty ((t.left ≫ x.left : P.X.toSchPseudofunctor ⟶
        (schemeStack L.left).toSchPseudofunctor) ≅ f.left) ∧
      Nonempty ((t.left ≫ y.left : P.X.toSchPseudofunctor ⟶
        (schemeStack R.left).toSchPseudofunctor) ≅ g.left) ∧
      ∀ V z, ((t.left.app V).toFunctor.obj z).down.as ≫ p.left =
        ((f.left.app V).toFunctor.obj z).down.as ∧
        ((t.left.app V).toFunctor.obj z).down.as ≫ q.left =
        ((g.left.app V).toFunctor.obj z).down.as := by
  have w : f.left.vcomp (schemeOverStack L).toBase =
      g.left.vcomp (schemeOverStack R).toBase := (Over.w f).trans (Over.w g).symm
  obtain ⟨t,⟨e⟩,⟨d⟩⟩ := isTwoCartesian_lift_over_stack h f.left g.left (eqToIso w)
  have ht : t.vcomp (schemeOverStack T).toBase = P.toBase := by
    have wx : x.left.vcomp (schemeOverStack L).toBase = (schemeOverStack T).toBase := Over.w x
    have wf : f.left.vcomp (schemeOverStack L).toBase = P.toBase := Over.w f
    rw [← wx,← wf]
    apply hom_schemeStack_eq_of_iso
    exact (Bicategory.associator (B := SchPseudofunctor.{u}) t x.left (schemeOverStack L).toBase).symm ≪≫ Bicategory.whiskerRightIso e _
  let test : StackOver.Hom P (schemeOverStack T) := Over.homMk t ht
  refine ⟨test,⟨e⟩,⟨d⟩,fun V z => ?_⟩
  have ex : t.vcomp x.left = f.left := hom_schemeStack_eq_of_iso e
  have ey : t.vcomp y.left = g.left := hom_schemeStack_eq_of_iso d
  rw [hx,schemeStackMap_def] at ex
  rw [hy,schemeStackMap_def] at ey
  rw [← ex,← ey]
  exact ⟨rfl,rfl⟩

end HodgeAtoms
