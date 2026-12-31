module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.flatTensorComposite

public section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
namespace HodgeAtoms

/-- Compute the tensor comparison on resolutions when the first functor is
given by invertible oplax structure and the second factors on complexes. -/
theorem flatTensorComposite_factor
    {A B D E C : Type*} [Category* A] [Category* B] [Category* D] [Category* E] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D]
    (H : A ⥤ B) [H.OplaxMonoidal] [IsIso (Functor.OplaxMonoidal.η H)]
    [∀ x y, IsIso (Functor.OplaxMonoidal.δ H x y)]
    (J : B ⥤ D) [J.LaxMonoidal] (Q : E ⥤ A) (U : E ⥤ C)
    (P : C ⥤ B) (R : C ⥤ D) (a : Q ⋙ H ⟶ U ⋙ P) (j : P ⋙ J ≅ R)
    (x y z : E) (v : C) (s : Q.obj x ⊗ Q.obj y ⟶ Q.obj z)
    (w : P.obj (U.obj x) ⊗ P.obj (U.obj y) ⟶ P.obj v) (n : U.obj z ⟶ v)
    [IsIso (a.app x)] [IsIso (a.app y)] [IsIso w]
    (hδ : Functor.OplaxMonoidal.δ H (Q.obj x) (Q.obj y) ≫ (a.app x ⊗ₘ a.app y) ≫ w =
      H.map s ≫ a.app z ≫ P.map n) :
    letI : H.Monoidal := Functor.Monoidal.ofOplaxMonoidal H
    let gd (X : E) := J.map (a.app X) ≫ j.hom.app (U.obj X)
    ∀ (p : R.obj (U.obj x) ⊗ R.obj (U.obj y) ⟶ R.obj v),
      μ J (P.obj (U.obj x)) (P.obj (U.obj y)) ≫ J.map w ≫ j.hom.app v =
        (j.hom.app (U.obj x) ⊗ₘ j.hom.app (U.obj y)) ≫ p →
      (μ (H ⋙ J) (Q.obj x) (Q.obj y) ≫ (H ⋙ J).map s ≫ gd z ≫ R.map n =
        (gd x ⊗ₘ gd y) ≫ p) ∧ IsIso ((H ⋙ J).map s ≫ gd z ≫ R.map n) := by
  letI : H.Monoidal := Functor.Monoidal.ofOplaxMonoidal H
  intro gd p hp
  have hr := flatTensorComposite_oplax H J s (a.app x) (a.app y) (a.app z) w (P.map n)
    (j.hom.app (U.obj x)) (j.hom.app (U.obj y)) (j.hom.app (U.obj z)) (j.hom.app v)
    p (R.map n) hδ hp (j.hom.naturality n)
  dsimp only [gd]
  simp only [Category.assoc]
  exact hr
end HodgeAtoms
