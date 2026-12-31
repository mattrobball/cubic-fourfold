module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_fibre
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transport a sum section back along the cone comparison and split it
at the marked cone point. The first component is the cone section and
the second is the universal section on the intermediate bundle. -/
theorem coneSpecialization_sumTransport {W : StackInGroupoids.{0}} {hW : IsDeligneMumford W}
    {c : ℕ} (Q U : StackFiniteLocallyFreeModule W)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W hW c U)
    {x y : G.total.toSchPseudofunctor.CoGrothendieck}
    {t : W.toSchPseudofunctor.CoGrothendieck} (h : t = (map G.proj).obj y)
    (χ : y ⟶ x) [IsIso χ] :
    let L := stackFiniteLocallyFree_biprod Q U
    let M := stackFiniteLocallyFree_pullback G.proj Q
    let p := stackFiniteLocallyFree_biprod_fst Q U
    let q := stackFiniteLocallyFree_biprod_snd Q U
    let r := (map G.proj).map (inv χ) ≫ eqToHom h.symm
    let z := op ((map G.proj).obj x)
    ∀ (v : L.carrier.val.obj (op t)) (s : M.carrier.val.obj (op x))
      (_ : HEq (p.val.app (op t) v) (M.carrier.val.map χ.op s))
      (_ : HEq (q.val.app (op t) v) (G.universal.1 (op y))),
      HEq (p.val.app z (L.carrier.val.map r.op v)) s ∧
      q.val.app z (L.carrier.val.map r.op v) = G.universal.1 (op x) := by
  subst t
  intro L M p q r z v s hp hq
  obtain ⟨e, h₁, h₂, hn, -⟩ := stackFiniteLocallyFree_biprod_sections_equiv Q U
  have hr : r = (map G.proj).map (inv χ) := Category.comp_id _
  rw [hr, ← h₁, ← h₂, hn, h₁, h₂]
  have hp' : p.val.app _ v = Q.carrier.val.map ((map G.proj).map χ).op s := eq_of_heq hp
  have hq' : q.val.app _ v = G.universal.1 (op y) := eq_of_heq hq
  rw [hp', hq']
  constructor
  · apply heq_of_eq
    let F := M.carrier.val.presheaf
    have h : χ.op ≫ (inv χ).op = 𝟙 (op x) := congrArg Quiver.Hom.op (IsIso.inv_hom_id χ)
    have g := (F.map_comp χ.op (inv χ).op).symm.trans
      ((congrArg F.map h).trans (F.map_id _))
    exact congrArg (fun f => f.hom s) g
  · exact G.universal.2 (inv χ).op

end HodgeAtoms.Stack
