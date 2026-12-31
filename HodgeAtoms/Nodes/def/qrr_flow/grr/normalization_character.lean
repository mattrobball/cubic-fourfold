module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.whitney
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.index_stabilize
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- An exact sequence from the glued direct image to the branch sum and
then the common evaluation gives one negative evaluation character. -/
theorem qrrFlowGRRNormalizationCharacter
    (Q : StackOver (Spec (CommRingCat.of ℂ))) (hQ : IsSeparatedDMFiniteType Q)
    (G L R D : StackFiniteLocallyFreeModule Q.X)
    (g l r d : ℕ)
    (hg : ∀ x t, (G.pullback x).rank t = g) (hl : ∀ x t, (L.pullback x).rank t = l)
    (hr : ∀ x t, (R.pullback x).rank t = r) (hd : ∀ x t, (D.pullback x).rank t = d) :
    let A := fun E : StackFiniteLocallyFreeModule Q.X => stackFiniteLocallyFree_toEtale E
    ∀ (u : A G ⟶ A L ⊞ A R) (v : A L ⊞ A R ⟶ A D) (w : u ≫ v = 0),
    (ShortComplex.mk u v w).ShortExact → ∀ (k : ℕ) (m : ℤ),
    (dmStackChernCharacter Q hQ).1 G g hg k m =
      (dmStackChernCharacter Q hQ).1 L l hl k m +
      (dmStackChernCharacter Q hQ).1 R r hr k m -
      (dmStackChernCharacter Q hQ).1 D d hd k m := by
  intro A u v w h k m
  let B := stackFiniteLocallyFree_biprod L R
  have hb := stackFiniteLocallyFree_biprod_rank.{0} L R l r hl hr
  obtain ⟨e⟩ := toEtale_biprod_iso L R
  obtain ⟨i, p, z, hi⟩ := HodgeAtoms.exists_shortExact_of_iso h (Iso.refl (A G)) e (Iso.refl (A D))
  obtain ⟨i', p', z', hi'⟩ := HodgeAtoms.exists_shortExact_of_iso
    (ShortComplex.Splitting.ofHasBinaryBiproduct (A L) (A R)).shortExact
      (Iso.refl (A L)) e (Iso.refl (A R))
  have h₁ := ((chernOperations_whitney Q hQ).2 G B D g (l+r) d hg hb hd i p z hi).2 k m
  have h₂ := ((chernOperations_whitney Q hQ).2 L B R l (l+r) r hl hb hr i' p' z' hi').2 k m
  rw [← h₂, h₁, add_sub_cancel_right]

end HodgeAtoms.Stack
