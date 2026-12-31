module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.semi_simplex_double
import HodgeAtoms.Nodes.«def».stack_layer.strictify_represented_diagram_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition

public noncomputable section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u


set_option backward.isDefEq.respectTransparency false in
theorem repeatedVertex_fst {U G : SchPseudofunctor.{u}} (a : U ⟶ G)
    {I J K : Type} (q : J → I) (r s : K → J) (h : q ∘ r = q ∘ s)
    {A : SchemePresheaf.{u}}
    (E : Bicategory.Equivalence (relativeCechLevel.{u+1,u,u,u+1} K (𝟙 G) a)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u+1} A))
    (T : Scheme.{u}ᵒᵖ)
    (x : (relativeCechLevel.{u+1,u,u,u+1} I (𝟙 G) a).obj ⟨T⟩)
    (y : (relativeCechLevel.{u+1,u,u,u+1} J (𝟙 G) a).obj ⟨T⟩)
    (z : (relativeCechLevel.{u+1,u,u,u+1} K (𝟙 G) a).obj ⟨T⟩)
    (d : ((relativeCechReindex.{u+1,u,u,u+1} q (𝟙 G) a).app ⟨T⟩).toFunctor.obj x ≅ y)
    (p : ((relativeCechReindex.{u+1,u,u,u+1} r (𝟙 G) a).app ⟨T⟩).toFunctor.obj y ⟶ z)
    (b : ((relativeCechReindex.{u+1,u,u,u+1} s (𝟙 G) a).app ⟨T⟩).toFunctor.obj y ⟶ z) :
    p.fst = b.fst := by
  let R (v : K → J) := ((relativeCechReindex.{u+1,u,u,u+1} v (𝟙 G) a).app ⟨T⟩).toFunctor
  let L (v : K → I) := ((relativeCechReindex.{u+1,u,u,u+1} v (𝟙 G) a).app ⟨T⟩).toFunctor.obj x
  have thin (v w : K → I) (e : v = w) (f : L v ⟶ z) (g : L w ⟶ z) :
      f.fst = g.fst := by
    subst w
    have := E.isEquivalence_hom_app ⟨T⟩
    have : ((E.hom.app ⟨T⟩).toFunctor).Faithful := Functor.IsEquivalence.faithful
    have hfg : f = g := (E.hom.app ⟨T⟩).toFunctor.map_injective (Subsingleton.elim _ _)
    rw [hfg]
  have eq : d.hom.fst ≫ p.fst = d.hom.fst ≫ b.fst :=
    thin _ _ h ((R r).map d.hom ≫ p) ((R s).map d.hom ≫ b)
  have hdi : d.inv.fst ≫ d.hom.fst = 𝟙 _ := congrArg (fun m => m.fst) d.inv_hom_id
  have e := congrArg (d.inv.fst ≫ ·) eq
  rwa [← Category.assoc, ← Category.assoc, hdi, Category.id_comp, Category.id_comp] at e

end HodgeAtoms.Stack
