module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
/-- A right translation between identified trivial torsors carries the
same group coordinate after changing both endpoint identifications. -/
theorem mixedTranslationTransport {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {a b x y : Over S} (hx : a = x) (hy : b = y) (e : a = b)
    {V : Scheme.{0}} (f : V ⟶ G.X.left) (g : b ⟶ G.X) (p : b.left = V)
    (hg : g.left = eqToHom p ≫ f) :
    let L := trivialTorsorFunctor G
    ∀ {u v : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
      (i : u ⟶ L.obj a) (j : v ⟶ L.obj b) (α : u ⟶ v),
      α ≫ j = i ≫ L.map (eqToHom e) ≫ trivialTorsorRightTranslation G g →
      ∃ (h : x.left = V) (d : x = y) (g' : x ⟶ G.X),
        g'.left = eqToHom h ≫ f ∧
        α ≫ j ≫ L.map (eqToHom hy) =
          (i ≫ L.map (eqToHom hx)) ≫ trivialTorsorRightTranslation G g' ≫ L.map (eqToHom d) := by
  subst x y a
  intro L u v i j α h
  refine ⟨p, rfl, g, hg, ?_⟩
  simp only [eqToHom_refl, L.map_id b, Category.id_comp, Category.comp_id] at h ⊢
  exact h.trans (congrArg (i ≫ ·) (Category.comp_id (trivialTorsorRightTranslation G g)).symm)
end HodgeAtoms
