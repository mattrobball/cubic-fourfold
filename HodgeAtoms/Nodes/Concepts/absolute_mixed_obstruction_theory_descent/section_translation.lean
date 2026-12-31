module

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.torsor_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action

public section
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- Translating a trivialization before evaluating the universal arrow acts on the
corresponding section by the same group element. -/
theorem mixedTorsorSectionTranslation {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    let L := trivialTorsorFunctor G
    let R := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let e := eqToIso (trivialTorsorFunctor_forget G)
    ∀ (y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
      (ε : L.obj y.fiber.E ⟶ y),
      (trivialTorsorPointedFamily G).sec y.fiber.E ≫ R.map ε = e.hom.app y.fiber.E →
      letI := y.fiber.act
      ∀ {V : Over S} (g : V ⟶ G.X) (x : V ⟶ y.fiber.E),
        trivialTorsorRightTranslation G g ≫ L.map x ≫ ε = L.map (g • x) ≫ ε := by
  intro L R e y ε h V g x
  let := y.fiber.act
  obtain ⟨a, ha⟩ := trivialTorsorAdjunction G
  have eval (f : V ⟶ y.fiber.E) : a.homEquiv V y (L.map f ≫ ε) = f := by
    rw [a.homEquiv_naturality_left, ha, h, Iso.inv_hom_id_app]
    exact Category.comp_id f
  apply (a.homEquiv V y).injective
  rw [eval]
  conv_rhs => arg 2; rw [← eval x]
  rw [ha, ha, R.map_comp]
  let φ := (torsorTotalSpace G).map (L.map x ≫ ε)
  let : ModObj G.X (L.obj V).fiber.E := (L.obj V).fiber.act
  have equiv (b : (L.obj V).base ⟶ G.X) (s : (L.obj V).base ⟶ (L.obj V).fiber.E) :
      (b • s) ≫ φ.hom = b • (s ≫ φ.hom) := by
    change (lift b s ≫ γ[G.X, (L.obj V).fiber.E]) ≫ φ.hom =
      lift b (s ≫ φ.hom) ≫ γ[G.X, y.fiber.E]
    have he : γ[G.X, (L.obj V).fiber.E] ≫ φ.hom = (G.X ◁ φ.hom) ≫ γ[G.X, y.fiber.E] := φ.isModHom.smul_hom
    rw [Category.assoc, he, lift_whiskerLeft_assoc]
  let hV : (L.obj V).base = V := Functor.congr_obj (trivialTorsorFunctor_forget G) V
  simp only [eqToIso.inv, eqToHom_app]
  change eqToHom hV.symm ≫ (trivialTorsorPointedFamily G).sec V ≫
      ((torsorTotalSpace G).map (trivialTorsorRightTranslation G g)).hom ≫ φ.hom =
    g • (eqToHom hV.symm ≫ (trivialTorsorPointedFamily G).sec V ≫ φ.hom)
  rw [← Category.assoc ((trivialTorsorPointedFamily G).sec _),
    trivialTorsorRightTranslation_sec, equiv, ModObj.comp_smul,
    ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end HodgeAtoms
