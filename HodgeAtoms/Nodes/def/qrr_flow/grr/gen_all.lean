module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.gen_approx
import HodgeAtoms.Nodes.«def».qrr_flow.grr.span_sum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.sum
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- A field object belongs to the open complement precisely when it does not belong to the closed substack. -/
theorem qrrFieldAvoids {Y : StackInGroupoids.{0}} (V : ClosedSubstack Y)
    (K : Type) [Field K] (x : Y.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩) :
    (V.openComplementObjects Y).prop _ x ↔ ¬ V.objects.prop _ x := by
  constructor
  · intro h hx
    exact h K (𝟙 _) (V.isClosedUnderMapObj.map_obj hx (𝟙 _))
  intro h L _ g hg
  apply h
  let y := (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x
  apply ClosedSubstack.mem_of_points_eq V ⟨Spec (.of K),⟨.of K,Field.toIsField _,⟨Iso.refl _⟩⟩,x⟩
    ⟨Spec (.of L),⟨.of L,Field.toIsField _,⟨Iso.refl _⟩⟩,y⟩ _ hg
  refine Quot.sound ⟨Spec (.of L),⟨.of L,Field.toIsField _,⟨Iso.refl _⟩⟩,g,𝟙 _,⟨?_⟩⟩
  exact ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op (Spec (.of L))⟩)).app y).symm

/-- Repeated sums of a spanning frame open give spanning scheme opens of arbitrarily high complement codimension. -/
theorem qrrSpanningAll {B : StackOver S₀} {hB : IsSeparatedDMFiniteType B}
    {L : StackFiniteLocallyFreeModule B.X} (h : QrrSpanningOpen B hB L 1) (a : ℕ) :
    QrrSpanningOpen B hB L a := by
  induction a with
  | zero =>
    rw [qrrSpanningOpen_iff] at h ⊢
    obtain ⟨w,n,hn,r⟩ := h
    exact ⟨w,n,by omega,r⟩
  | succ a ih =>
    rw [qrrSpanningOpen_iff] at h ih ⊢
    obtain ⟨w₁,n₁,hw₁,_,V₁,Z₁,hd₁,s₁,U₁,e₁,he₁⟩ := ih
    obtain ⟨w₂,n₂,hw₂,_,V₂,Z₂,hd₂,s₂,U₂,e₂,he₂⟩ := h
    obtain ⟨E,V,Z,hd,hs,p,q,⟨hp⟩,⟨hq⟩,hz⟩ :=
      exists_schemeOpenSum hB V₁ Z₁ hd₁ U₁ e₁ he₁ V₂ Z₂ hd₂ U₂ e₂ he₂
    refine ⟨w₁+w₂,n₁+n₂,by omega,E,V,Z,hd,?_,hs⟩
    refine qrrSpanSum L _ Z p.left _ Z₁ hp s₁ q.left _ Z₂ hq s₂ ?_
    intro K _ y hy
    rw [qrrFieldAvoids Z K y,hz] at hy
    apply Or.imp (qrrFieldAvoids Z₁ K _).mpr (qrrFieldAvoids Z₂ K _).mpr
    exact not_and_or.mp hy

end HodgeAtoms
