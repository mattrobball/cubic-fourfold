module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms

/-- Two translated arrows compose to the arrow with product label, allowing equality transports at the three vertices. -/
theorem mixedLabelComposition {S V : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {I : Type*} {C : Type*} [Category* C]
    (A : I → C) (R : I → Over S)
    (F : C ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) [F.Faithful]
    (e : ∀ i, F.obj (A i) ≅ (trivialTorsorFunctor G).obj (R i))
    (x y z x' y' z' : I) (hx : x = x') (hy : y = y') (hz : z = z')
    (f : A x ⟶ A y) (g : A y' ⟶ A z) (h : A x' ⟶ A z')
    (a b c : V ⟶ G.X.left)
    (prod : ∀ {t : V ⟶ S} (u v : Over.mk t ⟶ G.X), u.left = a → v.left = b → (u * v).left = c) :
    let L := trivialTorsorFunctor G
    let marked := fun (i j : I) (m : A i ⟶ A j) (l : V ⟶ G.X.left) =>
      ∃ (p : (R i).left = V) (d : R i = R j) (u : R i ⟶ G.X),
        u.left = eqToHom p ≫ l ∧
        (e i).inv ≫ F.map m ≫ (e j).hom = trivialTorsorRightTranslation G u ≫ L.map (eqToHom d)
    marked x y f a → marked y' z g b → marked x' z' h c →
    f ≫ eqToHom (congrArg A hy) ≫ g = eqToHom (congrArg A hx) ≫ h ≫ eqToHom (congrArg A hz.symm) := by
  subst x' y' z'
  intro L marked hf hg hh
  obtain ⟨p,d,u,hu,ef⟩ := hf
  obtain ⟨p',d',v,hv,eg⟩ := hg
  obtain ⟨_,d'',w,hw,eh⟩ := hh
  have mul (U : Over S) (t : U.left = V) (r s m : U ⟶ G.X)
      (hr : r.left = eqToHom t ≫ a) (hs : s.left = eqToHom t ≫ b)
      (hm : m.left = eqToHom t ≫ c) : r * s = m := by
    cases t
    simp only [eqToHom_refl, Category.id_comp] at hr hs hm
    apply Over.OverMorphism.ext
    exact (prod (t := U.hom) r s hr hs).trans hm.symm
  have hv' : (eqToHom d ≫ v).left = eqToHom p ≫ b := by
    have hd : (eqToHom d).left = eqToHom (congrArg Over.left d) :=
      eqToHom_map (Over.forget S) d
    rw [Over.comp_left, hd, hv, eqToHom_trans_assoc]
  have hm := mul (R x) p u (eqToHom d ≫ v) w hu hv' hw
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply F.map_injective
  apply (cancel_epi (e x).inv).mp
  apply (cancel_mono (e z).hom).mp
  rw [Category.assoc, Category.assoc, eh, F.map_comp, Category.assoc]
  calc
    _ = ((e x).inv ≫ F.map f ≫ (e y).hom) ≫ ((e y).inv ≫ F.map g ≫ (e z).hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
      rw [ef, eg, Category.assoc, ← Category.assoc (L.map _),
        ← trivialTorsorRightTranslation_naturality, Category.assoc, ← L.map_comp,
        eqToHom_trans, ← Category.assoc, trivialTorsorRightTranslation_mul, hm]

end HodgeAtoms
