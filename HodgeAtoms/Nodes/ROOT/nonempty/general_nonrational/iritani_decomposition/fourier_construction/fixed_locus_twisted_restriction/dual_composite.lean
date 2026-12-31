module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Transport the ambient coefficient identity to the two actual maps
to the target of the universal curve. -/
theorem bigJFixed_dual_composite {X Y Z T : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hT : IsDeligneMumford T)
    (l k : StackInGroupoids.Hom Y X) (i : StackInGroupoids.Hom Z Y)
    (θ θ' : StackInGroupoids.Hom Z X) (e : Cell(Z,X;i.vcomp l,θ))
    (e' : Cell(Z,X;i.vcomp k,θ')) (F : StackInGroupoids.Hom X T) (K : D[T]) :
    let A := (dmStackDerivedPullback F hT hX).obj (complexDual K)
    let B := (dmStackDerivedPullback F hT hX).obj K
    let m := dualPullback hT hX F K
    let η := dmEtaleDerivedTriangleComparison l i θ e hY hX hZ
    let ξ := dmEtaleDerivedTriangleComparison k i θ' e' hY hX hZ
    let P := dmStackDerivedPullback l hX hY
    let Q := dmStackDerivedPullback k hX hY
    let L := dmStackDerivedPullback i hY hZ
    let c := dmDerivedPullbackCompIso F θ hT hX hZ
    let b := dmDerivedPullbackCompIso F θ' hT hX hZ
    ∀ (α : Q.obj A ⟶ P.obj A) (d : P.obj B ⟶ Q.obj B),
    α ≫ P.map m ≫ dualPullback hX hY l B =
      Q.map m ≫ dualPullback hX hY k B ≫ complexDualMap d →
    let χ := b.hom.app (complexDual K) ≫ ξ.inv.app A ≫ L.map α ≫ η.hom.app A ≫
      c.inv.app (complexDual K)
    let φ := c.hom.app K ≫ η.inv.app B ≫ L.map d ≫ ξ.hom.app B ≫ b.inv.app K
    χ ≫ dualPullback hT hZ (θ.vcomp F) K =
      dualPullback hT hZ (θ'.vcomp F) K ≫ complexDualMap φ := by
  intro A B m η ξ P Q L c b α d ha χ φ
  have ht := bigJFixed_dual_transport hX hY hZ l k i θ θ' e e' m α d ha
  have hf (r : StackInGroupoids.Hom Z X) :=
    bigJFixed_dual_comp hX hZ hT r F (u := r.vcomp F) (Iso.refl _) K
  simp only [dmEtaleDerivedTriangleComparison_eq,
    dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_refl_app,
    Category.comp_id] at hf
  dsimp only [m] at ht
  rw [hf θ, ← Category.assoc ((dmStackDerivedPullback θ' hX hZ).map _), hf θ'] at ht
  have h := congrArg (fun x => b.hom.app (complexDual K) ≫ x ≫ complexDualMap (c.hom.app K)) ht
  simpa only [χ, φ, b, c, A, B, η, ξ, L, Category.assoc, Iso.hom_inv_id_app_assoc,
    ← complexDualMap_comp, Iso.hom_inv_id_app, complexDualMap_id, Category.comp_id] using h

end HodgeAtoms.Stack
