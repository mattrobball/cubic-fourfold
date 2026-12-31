module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_pasting
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The inverse cotangent action over a fixed chart, in the canonical
pullback coordinates supplied by the evaluation map. -/
theorem fixedEvaluationDescent
    {S G Y : Scheme.{0}} (y : Y ⟶ S) {Z W F : StackInGroupoids.{0}}
    (P : StackOver G) (hP : IsDeligneMumford P.X)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) (hF : IsDeligneMumford F)
    (inc : StackInGroupoids.Hom Z (schemeStack Y)) (h : StackInGroupoids.Hom W P.X)
    (q : StackInGroupoids.Hom W Z) (p a : StackInGroupoids.Hom P.X (schemeStack Y))
    (u : StackInGroupoids.Hom F W) (σ : StackInGroupoids.Hom (schemeStack Y) P.X)
    (i : StackInGroupoids.Hom F (schemeStack Y)) (hi : (u.vcomp q).vcomp inc = i)
    (g : StackInGroupoids.Hom (schemeStack Y) (schemeStack Y)) (ha : i = i.vcomp g)
    (c : Cell(W, schemeStack Y; q.vcomp inc, h.vcomp p))
    (ac : Cell(W, schemeStack Y; q.vcomp inc, h.vcomp a))
    (b : Cell(F, P.X; u.vcomp h, i.vcomp σ))
    (s : S ⟶ G) (hs : σ.vcomp P.toBase = schemeStackMap (y ≫ s))
    (hp : σ.vcomp p = Pseudofunctor.StrongTrans.id (schemeStack Y).toSchPseudofunctor)
    (hg : σ.vcomp a = g) (hy : g.vcomp (schemeStackMap y) = schemeStackMap y) :
    let hS := schemeStack_isDeligneMumford S
    let hG := schemeStack_isDeligneMumford G
    let hY := schemeStack_isDeligneMumford Y
    let Y' := schemeStackMap y
    let Ω := dmBaseDifferentials hY Y'
    let N := dmBaseDifferentials hP P.toBase
    ∀ (d : (dmModulePullback p hY hP).obj Ω ≅ N)
      (e : (dmModulePullback a hY hP).obj Ω ≅ N)
      (D : (dmModulePullback g hY hY).obj Ω ≅ Ω),
      DmRelativeDifferentialOnSections hS hY hG hP Y' P.toBase p d.hom →
      DmRelativeDifferentialOnSections hS hY hG hP Y' P.toBase a e.hom →
      DmRelativeDifferentialOnSections hS hY hS hY Y' Y' g D.hom →
    let U := (dmModulePullback inc hY hZ).obj Ω
    let R := dmModulePullback u hW hF
    let C := dmModulePullback i hY hF
    let φ := (dmModulePullbackCongr hY hF ha).hom.app Ω ≫
      (dmModulePullbackComp i g hF hY hY).inv.app Ω ≫ C.map D.hom
    let E := (dmModulePullbackComp u q hF hW hZ).hom.app U ≫
      (dmModulePullbackComp (u.vcomp q) inc hF hZ hY).hom.app Ω ≫
        (dmModulePullbackCongr hY hF hi).hom.app Ω
    R.map (fixedModuleDescentIso inc h p a q q c ac hY hZ hP hW Ω (d ≪≫ e.symm)).hom ≫
      E ≫ φ = E := by
  intro hS hG hY Y' Ω N d e D hd he hD U R C φ E
  let X : StackOver S := ⟨schemeStack Y, Y'⟩
  let idS := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
  have cp : Cell(schemeStack Y, schemeStack S; (σ.vcomp p).vcomp Y', Y'.vcomp idS) := by
    rw [hp]
    exact Pseudofunctor.StrongTrans.leftUnitor Y' ≪≫ (Pseudofunctor.StrongTrans.rightUnitor Y').symm
  have ca : Cell(schemeStack Y, schemeStack S; (σ.vcomp a).vcomp Y', Y'.vcomp idS) :=
    eqToIso ((congrArg (fun x => x.vcomp Y') hg).trans hy) ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor Y').symm
  have η (x : StackInGroupoids.Hom (schemeStack Y) (schemeStack Y)) :
      Cell(schemeStack Y, schemeStack Y; x, x.vcomp (σ.vcomp p)) := by
    rw [hp]
    exact (Pseudofunctor.StrongTrans.rightUnitor x).symm
  have hsub : ∀ l r : StackInGroupoids.Hom F (schemeStack Y),
      Subsingleton (Cell(F, schemeStack Y; l, r)) := by
    intro l r
    refine ⟨fun α β => ?_⟩
    ext V x
    exact uliftDiscrete_hom_subsingleton _ _
  have hf : StackInGroupoids.Hom.IsFiberwiseEquiv (X := schemeStack Y) (Y := schemeStack Y)
      (σ.vcomp p) := hp.symm ▸ StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack Y)
  obtain ⟨t, ht⟩ := bigJFixed_section_differential y X P hY hP σ p s hs hf cp d hd
  let D₀ := (dmModulePullbackComp σ p hY hP hY).inv.app Ω ≫
      (dmModulePullback σ hP hY).map d.hom ≫ t.hom
  have : IsIso D₀ := by unfold D₀; infer_instance
  have hD₀ := dmRelativeDifferentialChainRule hS hG hS hY hP hY Y' P.toBase Y' σ p ht hd
  have chain := bigJFixed_section_chain y X P hY hP σ p p (σ.vcomp p)
    (η _) cp d hd d hd t ht (asIso D₀) hD₀
  have h0 : i = i.vcomp (σ.vcomp p) := by
    rw [hp]
    exact (Category.comp_id (obj := StackInGroupoids.{0}) i).symm
  have hproj := squarePullbackMap_projection hZ hY hW hP hF inc h q p u σ i hi c b
    (η _) h0 hsub d t chain
  let L := squarePullbackMap hZ hY hW hP inc p q h c d.hom
  let J := squarePullbackMap hZ hY hW hP inc a q h ac e.hom
  let B := squarePullbackMap hW hP hF hY h σ u i b t.hom
  have hE : E = R.map L ≫ B := by
    unfold E
    rw [← hproj, Iso.hom_inv_id_app_assoc]
  let ηg := (eqToIso hg : Cell(schemeStack Y, schemeStack Y; σ.vcomp a, g)) ≪≫ η g
  have hact := bigJFixed_section_chain y X P hY hP σ p a g ηg ca d hd e he t ht D hD
  have hj : R.map J ≫ B = (R.map L ≫ B) ≫ φ :=
    bigJFixed_square_pasting hZ hY hW hP hF hY inc h q p a u σ i g c ac b ηg ha hsub d e t D hact
  rw [hE, ← hj, ← Category.assoc, ← R.map_comp]
  exact congrArg (fun f => R.map f ≫ B)
    (fixedModuleDescentIso_hom_comp_squarePullbackMap hZ hY hW hP inc h p a q q c ac d e)

end HodgeAtoms
