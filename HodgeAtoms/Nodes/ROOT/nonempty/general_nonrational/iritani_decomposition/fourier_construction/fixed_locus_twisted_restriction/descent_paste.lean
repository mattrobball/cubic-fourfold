module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_pasting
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

/-- The descent is the quotient of two induced square maps. Use the
projection square as the chart identification. -/
theorem bigJFixed_descent_paste
    {Z X W P F Y : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X)
    (hW : IsDeligneMumford W) (hP : IsDeligneMumford P)
    (hF : IsDeligneMumford F) (hY : IsDeligneMumford Y)
    (inc : StackInGroupoids.Hom Z X) (h : StackInGroupoids.Hom W P)
    (q : StackInGroupoids.Hom W Z)
    (q₁ : StackInGroupoids.Hom W Z) (hq : q₁ = q)
    (p a : StackInGroupoids.Hom P X)
    (u : StackInGroupoids.Hom F W) (σ : StackInGroupoids.Hom Y P)
    (i : StackInGroupoids.Hom F Y) (g : StackInGroupoids.Hom Y Y)
    (c : Cell(W, X; q.vcomp inc, h.vcomp p))
    (ac : Cell(W, X; q₁.vcomp inc, h.vcomp a))
    (b : Cell(F, P; u.vcomp h, i.vcomp σ))
    (η : Cell(Y, X; σ.vcomp a, g.vcomp (σ.vcomp p)))
    (ha : i = i.vcomp g)
    (hsub : ∀ l r : StackInGroupoids.Hom F X, Subsingleton (Cell(F, X; l, r)))
    {Ω : DifferentialStackModules X} {N : DifferentialStackModules P}
    {V : DifferentialStackModules Y}
    (d : (dmModulePullback p hX hP).obj Ω ≅ N)
    (e : (dmModulePullback a hX hP).obj Ω ≅ N)
    (t : (dmModulePullback σ hP hY).obj N ≅ V)
    (D : (dmModulePullback g hY hY).obj V ≅ V)
    (hc : (dmModulePullbackComp σ a hY hP hX).inv.app Ω ≫
      (dmModulePullback σ hP hY).map e.hom ≫ t.hom =
    (etalePullbackTwoIso hX hY η).hom.app Ω ≫
      (dmModulePullbackComp g (σ.vcomp p) hY hY hX).inv.app Ω ≫
      (dmModulePullback g hY hY).map
        ((dmModulePullbackComp σ p hY hP hX).inv.app Ω ≫
          (dmModulePullback σ hP hY).map d.hom ≫ t.hom) ≫ D.hom) :
    let R := dmModulePullback u hW hF
    let C := dmModulePullback i hY hF
    let φ : C.obj V ⟶ C.obj V :=
      (dmModulePullbackCongr hY hF ha).hom.app V ≫
      (dmModulePullbackComp i g hF hY hY).inv.app V ≫ C.map D.hom
    let U := (dmModulePullback inc hX hZ).obj Ω
    let A := fixedModuleDescentIso inc h p a q q₁ c ac hX hZ hP hW Ω (d ≪≫ e.symm) ≪≫
      (dmModulePullbackCongr hZ hW hq).app U
    ∃ E : R.obj ((dmModulePullback q hZ hW).obj U) ≅ C.obj V,
      R.map A.hom ≫ E.hom ≫ φ = E.hom := by
  subst q₁
  intro R C φ U A
  let L := squarePullbackMap hZ hX hW hP inc p q h c d.hom
  let J := squarePullbackMap hZ hX hW hP inc a q h ac e.hom
  let B := squarePullbackMap hW hP hF hY h σ u i b t.hom
  have : IsIso L := isIso_squarePullbackMap hZ hX hW hP inc p q h c d.hom
  have : IsIso B := isIso_squarePullbackMap hW hP hF hY h σ u i b t.hom
  have hp : R.map J ≫ B = (R.map L ≫ B) ≫ φ :=
    bigJFixed_square_pasting hZ hX hW hP hF hY inc h q p a u σ i g c ac b η ha hsub d e t D hc
  have hA : A.hom ≫ J = L := by
    dsimp only [A, Iso.trans_hom, Iso.app_hom]
    rw [dmModulePullbackCongr_hom_app, eqToHom_refl, Category.comp_id]
    exact fixedModuleDescentIso_hom_comp_squarePullbackMap hZ hX hW hP inc h p a q q c ac d e
  refine ⟨asIso (R.map L ≫ B), ?_⟩
  change R.map A.hom ≫ (R.map L ≫ B) ≫ φ = R.map L ≫ B
  rw [← hp, ← Category.assoc, ← R.map_comp, hA]

end HodgeAtoms
