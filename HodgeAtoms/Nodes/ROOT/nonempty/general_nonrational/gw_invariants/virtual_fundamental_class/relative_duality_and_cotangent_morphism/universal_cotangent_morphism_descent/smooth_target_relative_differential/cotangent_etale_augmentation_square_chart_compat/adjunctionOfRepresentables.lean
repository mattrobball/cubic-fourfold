module

public import Mathlib.CategoryTheory.Sites.Continuous
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedIdealSheafInclusion

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w

/-- If inverse image on sheafified representables is represented by P,
the right adjoint is restriction along P. Its transpose on sections is
evaluation at the image of the identity of the representing object. -/
theorem adjunctionOfRepresentables {C D : Type w} [SmallCategory C] [SmallCategory D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasWeakSheafify J (Type w)]
    (P : C ⥤ D) {L : Sheaf J (Type w) ⥤ Sheaf K (Type w)}
    {R : Sheaf K (Type w) ⥤ Sheaf J (Type w)} (a : L ⊣ R)
    (e : P ⋙ yoneda ≅ yoneda ⋙ presheafToSheaf J (Type w) ⋙ L ⋙ sheafToPresheaf K (Type w)) :
    ∃ (_ : P.IsContinuous J K),
      ∃ a' : L ⊣ P.sheafPushforwardContinuous (Type w) J K,
        ∀ {X : Sheaf J (Type w)} {H : Sheaf K (Type w)}
          (f : L.obj X ⟶ H) (V : C) (x : X.obj.obj (op V)),
          ((a'.homEquiv _ _ f).hom.app (op V)) x =
            ((L.map (((sheafificationAdjunction J (Type w)).homEquiv _ X).symm
              (yonedaEquiv.symm x)) ≫ f).hom.app (op (P.obj V)))
                ((e.hom.app V).app (op (P.obj V)) (𝟙 _)) := by
  let A := presheafToSheaf J (Type w)
  let aJ := sheafificationAdjunction J (Type w)
  let E (H : Sheaf K (Type w)) (V : C) :
      (R.obj H).obj.obj (op V) ≃ H.obj.obj (op (P.obj V)) :=
    yonedaEquiv.symm.trans
      ((aJ.homEquiv (yoneda.obj V) (R.obj H)).symm.trans
        ((a.homEquiv _ _).symm.trans
          ((fullyFaithfulSheafToPresheaf K (Type w)).homEquiv.trans
            (((e.app V).symm.homCongr (Iso.refl H.obj)).trans yonedaEquiv))))
  have eval (H : Sheaf K (Type w)) (V : C) (z : A.obj (yoneda.obj V) ⟶ R.obj H) :
      E H V (yonedaEquiv (aJ.homEquiv _ _ z)) =
        yonedaEquiv (e.hom.app V ≫ ((a.homEquiv _ _).symm z).hom) := by
    change yonedaEquiv (e.hom.app V ≫ ((a.homEquiv _ _).symm
      ((aJ.homEquiv _ _).symm (yonedaEquiv.symm (yonedaEquiv (aJ.homEquiv _ _ z))))).hom ≫
        𝟙 H.obj) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.comp_id]
  let eH (H : Sheaf K (Type w)) : (R.obj H).obj ≅ P.op ⋙ H.obj := by
    refine NatIso.ofComponents (fun V => (E H V.unop).toIso) ?_
    intro V V' r
    ext x
    obtain ⟨z, rfl⟩ := ((aJ.homEquiv (yoneda.obj V.unop) (R.obj H)).trans
      yonedaEquiv).surjective x
    change E H V'.unop ((R.obj H).obj.map r (yonedaEquiv (aJ.homEquiv _ _ z))) =
      H.obj.map (P.map r.unop).op (E H V.unop (yonedaEquiv (aJ.homEquiv _ _ z)))
    have h := yonedaEquiv_naturality' (F := (R.obj H).obj) (aJ.homEquiv _ _ z) r
    rw [h, ← aJ.homEquiv_naturality_left, eval, eval,
      a.homEquiv_naturality_left_symm, yonedaEquiv_naturality]
    change yonedaEquiv (e.hom.app V'.unop ≫
      (L.map (A.map (yoneda.map r.unop))).hom ≫ ((a.homEquiv _ _).symm z).hom) = _
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun k => yonedaEquiv (k ≫ ((a.homEquiv _ _).symm z).hom))
      (e.hom.naturality r.unop).symm
  have cont : P.IsContinuous J K := by
    constructor
    intro H
    exact (isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_of_iso_iff (eH H)).1 (R.obj H).property)
  let iso : R ≅ P.sheafPushforwardContinuous (Type w) J K := by
    refine NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (eH H)) ?_
    intro H H' k
    apply Sheaf.hom_ext
    ext V x
    obtain ⟨z, rfl⟩ := ((aJ.homEquiv (yoneda.obj V.unop) (R.obj H)).trans
      yonedaEquiv).surjective x
    change E H' V.unop (((R.map k).hom.app V) (yonedaEquiv (aJ.homEquiv _ _ z))) =
      k.hom.app (op (P.obj V.unop)) (E H V.unop (yonedaEquiv (aJ.homEquiv _ _ z)))
    have h : (R.map k).hom.app V (yonedaEquiv (aJ.homEquiv _ _ z)) =
        yonedaEquiv (aJ.homEquiv _ _ (z ≫ R.map k)) := by
      rw [aJ.homEquiv_naturality_right, yonedaEquiv_comp]
      rfl
    rw [h, eval, eval, a.homEquiv_naturality_right_symm,
      ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, yonedaEquiv_comp]
  refine ⟨cont, a.ofNatIsoRight iso, ?_⟩
  intro X H f V x
  let z := (aJ.homEquiv (yoneda.obj V) X).symm (yonedaEquiv.symm x)
  have hx : yonedaEquiv (aJ.homEquiv _ _ z) = x := by
    dsimp only [z]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h : (a.homEquiv _ _ f).hom.app (op V) x =
      yonedaEquiv (aJ.homEquiv _ _ (z ≫ a.homEquiv _ _ f)) := by
    rw [aJ.homEquiv_naturality_right, yonedaEquiv_comp, hx]
    rfl
  rw [Stacks.AlgebraicGeometry.Space.ofNatIsoRight_homEquiv]
  change E H V ((a.homEquiv _ _ f).hom.app (op V) x) = _
  rw [h, eval, a.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
    yonedaEquiv_comp, yonedaEquiv_apply]

end HodgeAtoms.Stack
