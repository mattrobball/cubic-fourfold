module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.cancel.api
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.total.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms


/-- On total categories a lifted pullback followed by a slice map acts by the corresponding
composite of functors. -/
theorem mixedSwap_total_comp {B : Scheme.{0}} {U M : SchPseudofunctor.{0}}
    {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (l : U ⟶ M) (p : M ⟶ sliceExtension F) (R : F ⟶ F) :
    map ((l.vcomp p).vcomp (sliceExtensionMap R)) ⋙ sliceExtensionTotalComparison F =
      map l ⋙ (map p ⋙ sliceExtensionTotalComparison F) ⋙ map R := by
  change map ((l ≫ p) ≫ sliceExtensionMap R) ⋙ _ = _
  rw [Pseudofunctor.CoGrothendieck.map_comp_eq, Pseudofunctor.CoGrothendieck.map_comp_eq,
    Functor.assoc, Functor.assoc, mixedSwap_total, Functor.assoc]

/-- After lifting a self-map, precomposition of a pulled-back family can be computed on
the cover before applying the slice map. -/
theorem mixedSwap_total_pull {B : Scheme.{0}} {U M : SchPseudofunctor.{0}}
    {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (l : U ⟶ U) (z : U ⟶ M) (r : M ⟶ M) (p : M ⟶ sliceExtension F) (R : F ⟶ F)
    (hl : l.vcomp z = z.vcomp r) :
    map (z ≫ ((r.vcomp p).vcomp (sliceExtensionMap R))) ⋙ sliceExtensionTotalComparison F =
      map l ⋙ (map (z ≫ p) ⋙ sliceExtensionTotalComparison F) ⋙ map R := by
  have hz : z.vcomp ((r.vcomp p).vcomp (sliceExtensionMap R)) =
      (l.vcomp (z.vcomp p)).vcomp (sliceExtensionMap R) := by
    rw [← strongTrans_vcomp_assoc, ← strongTrans_vcomp_assoc, ← hl, strongTrans_vcomp_assoc l]
  change map (z.vcomp _) ⋙ _ = _
  rw [hz]
  exact mixedSwap_total_comp l (z.vcomp p) R

/-- A transformation transported along a pseudofunctor equality is determined by its
components and the arrows of its naturality isomorphisms before transport. -/
theorem mixedSwap_restriction {B : Scheme.{0}}
    {F G : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (h : F = G) (t : F ⟶ F) (u : G ⟶ G)
    (ha : ∀ i, HEq (t.app i) (u.app i))
    (hn : ∀ {i j} (f : i ⟶ j) (x : F.obj i) (y : G.obj i), HEq x y →
      HEq ((t.naturality f).hom.toNatTrans.app x) ((u.naturality f).hom.toNatTrans.app y)) :
    Eq.mp (congrArg (fun C : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1} => C ⟶ C) h) t = u := by
  subst G
  obtain ⟨a,n,_,_,_⟩ := t
  obtain ⟨b,m,_,_,_⟩ := u
  have : a = b := funext (fun i => eq_of_heq (ha i))
  subst b
  change Pseudofunctor.StrongTrans.mk a n _ _ _ = _
  congr 1
  funext i j f
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext x
  exact eq_of_heq (hn f x x HEq.rfl)

end HodgeAtoms
