module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_pasting
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The projection chart induced by a section is the canonical composition
comparison. The differential of the projected section acts idempotently
by the chain rule and invertibly by base change. -/
theorem squarePullbackMap_projection
    {Z Y W P F : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    (hW : IsDeligneMumford W) (hP : IsDeligneMumford P) (hF : IsDeligneMumford F)
    (inc : StackInGroupoids.Hom Z Y) (h : StackInGroupoids.Hom W P)
    (q : StackInGroupoids.Hom W Z) (p : StackInGroupoids.Hom P Y)
    (u : StackInGroupoids.Hom F W) (σ : StackInGroupoids.Hom Y P)
    (i : StackInGroupoids.Hom F Y) (hi : (u.vcomp q).vcomp inc = i)
    (c : Cell(W, Y; q.vcomp inc, h.vcomp p))
    (b : Cell(F, P; u.vcomp h, i.vcomp σ))
    (η : Cell(Y, Y; σ.vcomp p, (σ.vcomp p).vcomp (σ.vcomp p)))
    (ha : i = i.vcomp (σ.vcomp p))
    (hsub : ∀ l r : StackInGroupoids.Hom F Y, Subsingleton (Cell(F, Y; l, r)))
    {Ω : DifferentialStackModules Y} {N : DifferentialStackModules P}
    (d : (dmModulePullback p hY hP).obj Ω ≅ N)
    (t : (dmModulePullback σ hP hY).obj N ≅ Ω) :
    let g := σ.vcomp p
    let D := (dmModulePullbackComp σ p hY hP hY).inv.app Ω ≫
      (dmModulePullback σ hP hY).map d.hom ≫ t.hom
    D = (etalePullbackTwoIso hY hY η).hom.app Ω ≫
      (dmModulePullbackComp g g hY hY hY).inv.app Ω ≫
      (dmModulePullback g hY hY).map D ≫ D →
    let R := dmModulePullback u hW hF
    let L := squarePullbackMap hZ hY hW hP inc p q h c d.hom
    let B := squarePullbackMap hW hP hF hY h σ u i b t.hom
    (dmModulePullbackComp u q hF hW hZ).inv.app ((dmModulePullback inc hY hZ).obj Ω) ≫
      R.map L ≫ B =
      (dmModulePullbackComp (u.vcomp q) inc hF hZ hY).hom.app Ω ≫
        (dmModulePullbackCongr hY hF hi).hom.app Ω := by
  subst i
  intro g D hc R L B
  have : IsIso L := isIso_squarePullbackMap hZ hY hW hP inc p q h c d.hom
  have : IsIso B := isIso_squarePullbackMap hW hP hF hY h σ u _ b t.hom
  have : IsIso D := by unfold D; infer_instance
  let i := (u.vcomp q).vcomp inc
  have hφ : (dmModulePullbackCongr hY hF ha).hom.app Ω ≫
      (dmModulePullbackComp i g hF hY hY).inv.app Ω ≫ (dmModulePullback i hY hF).map D =
        𝟙 ((dmModulePullback i hY hF).obj Ω) := by
    apply (cancel_epi (R.map L ≫ B)).mp
    rw [Category.comp_id]
    exact (bigJFixed_square_pasting hZ hY hW hP hF hY inc h q p p u σ i g c c b η ha
      hsub d d t (asIso D) hc).symm
  have transport (x y : StackInGroupoids.Hom F Y) (cell : Cell(F, Y; x, y)) (he : x = y) :
      etalePullbackTwoIso hY hF cell = dmModulePullbackCongr hY hF he := by
    subst y
    rw [(hsub x x).elim cell (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory x),
      dmModuleFaceEtaleTwoIsoRefl, dmModulePullbackCongr_def, eqToIso_refl]
  dsimp only [R, L, B]
  rw [squarePullbackMap_paste, squarePullbackMap_def, transport _ _ _ ha, hφ,
    dmModulePullbackCongr_hom_app, eqToHom_refl]

end HodgeAtoms
