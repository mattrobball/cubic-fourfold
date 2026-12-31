module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone

public section
open CategoryTheory Limits CochainComplex DerivedCategory HomologicalComplex
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the cone equation on the cycle with right coordinate the identity
forces the same correction to work for both squares. -/
theorem coneSpecialization_adjustCone {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {K L : CochainComplex B ℤ} [K.IsStrictlyLE 0]
    (f : K ⟶ L) [IsIso (f.f 0)] {P C I J : B} (g : L.X (-1) ⟶ P)
    (hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → L.d i (-1) ≫ g = 0)
    (i : I ⟶ J) (q : J ⟶ C) (l : P ⟶ C) :
    let S := CochainComplex.singleFunctor B (-1)
    let u := mkHomToSingle g hg
    let e := singleFunctorIsoCompQ B (-1)
    ∀ (a : K ⟶ S.obj I) (b : L ⟶ S.obj J)
      (H : Homotopy (f ≫ b) (a ≫ S.map i))
      (w : f ≫ u = 0) (w' : S.map i ≫ S.map q = 0),
      Q.map (mappingCone.descShortComplex (ShortComplex.mk f u w)) ≫ (e.app P).inv ≫
        (DerivedCategory.singleFunctor B (-1)).map l =
      Q.map (mappingCone.mapOfHomotopy H) ≫
        Q.map (mappingCone.descShortComplex (ShortComplex.mk (S.map i) (S.map q) w')) ≫
          (e.app C).inv →
      let r := b.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) J).hom
      let γ := a.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) I).hom
      ∃ h : L.X 0 ⟶ J, f.f (-1) ≫ (r - L.d (-1) 0 ≫ h) = γ ≫ i ∧
        (r - L.d (-1) 0 ≫ h) ≫ q = g ≫ l := by
  intro S u e a b H w w' he r γ
  let E := singleObjXSelf (ComplexShape.up ℤ) (-1) J
  let v := L.d (-1) 0 ≫ inv (f.f 0)
  refine ⟨inv (f.f 0) ≫ H.hom 0 (-1) ≫ E.hom, ?_, ?_⟩
  · have h := H.comm (-1)
    have h₀ : H.hom (-1) (-2) = 0 :=
      (isZero_single_obj_X (ComplexShape.up ℤ) (-1) J (-2) (by decide)).eq_of_tgt _ _
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by decide), h₀, zero_comp, add_zero,
      HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
    have hi : (S.map i).f (-1) ≫ E.hom =
        (singleObjXSelf (ComplexShape.up ℤ) (-1) I).hom ≫ i := by
      simp [S, E, CochainComplex.singleFunctor, single_map_f_self]
    dsimp only [r, γ]
    rw [Preadditive.comp_sub, ← Category.assoc, h, Preadditive.add_comp,
      Category.assoc, Category.assoc, hi, ← Category.assoc (f.f (-1)) (L.d _ _),
      f.comm, Category.assoc, IsIso.hom_inv_id_assoc, add_sub_cancel_left, Category.assoc]
  · let z := (mappingCone.inr f).f (-1) - v ≫ (mappingCone.inl f).v 0 (-1) (by decide)
    have hz : ∀ j, (ComplexShape.up ℤ).Rel (-1) j → z ≫ (mappingCone f).d (-1) j = 0 := by
      intro j hj
      have : j = 0 := by change (-1 : ℤ) + 1 = j at hj; omega
      clear hj
      subst j
      have hd : K.d 0 1 = 0 := (K.isZero_of_isStrictlyLE 0 1 (by decide)).eq_of_tgt _ _
      unfold z v
      rw [Preadditive.sub_comp, mappingCone.inr_f_d, Category.assoc, mappingCone.inl_v_d f 0 (-1) 1 (by decide) (by decide),
        hd, zero_comp, sub_zero, Category.assoc, IsIso.inv_hom_id_assoc, sub_self]
    let t := mkHomFromSingle z hz
    let G := mappingCone.descShortComplex (ShortComplex.mk f u w)
    let T := mappingCone.descShortComplex (ShortComplex.mk (S.map i) (S.map q) w')
    let M := mappingCone.mapOfHomotopy H
    have hQ : Q.map (t ≫ G ≫ S.map l) = Q.map (t ≫ M ≫ T) := by
      have h' : Q.map G ≫ Q.map (S.map l) = Q.map M ≫ Q.map T := by
        change Q.map G ≫ 𝟙 _ ≫ Q.map (S.map l) = Q.map M ≫ Q.map T ≫ 𝟙 _ at he
        simpa only [Category.id_comp, Category.comp_id] using he
      simp only [Functor.map_comp, h']
    have faithful {x y : S.obj (L.X (-1)) ⟶ S.obj C} (h : Q.map x = Q.map y) : x = y := by
      obtain ⟨x,rfl⟩ := S.map_surjective x
      obtain ⟨y,rfl⟩ := S.map_surjective y
      exact congrArg S.map ((DerivedCategory.singleFunctor B (-1)).map_injective h)
    have eq := HomologicalComplex.congr_hom (faithful hQ) (-1)
    simp only [HomologicalComplex.comp_f] at eq
    have ht : t.f (-1) = _ := mkHomFromSingle_f z hz
    rw [ht, Category.assoc, Category.assoc, cancel_epi] at eq
    have hG : z ≫ G.f (-1) = u.f (-1) := by
      dsimp only [z, G, mappingCone.descShortComplex]
      simp [Preadditive.sub_comp]
    have hT : z ≫ M.f (-1) ≫ T.f (-1) = (b.f (-1) - v ≫ H.hom 0 (-1)) ≫ (S.map q).f (-1) := by
      dsimp only [z, M, T, mappingCone.descShortComplex]
      simp [Preadditive.sub_comp, Preadditive.add_comp]
    rw [← Category.assoc, hG, hT] at eq
    have hu : u.f (-1) = _ := mkHomToSingle_f g hg
    rw [hu] at eq
    have eq' := congrArg (fun x => x ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) C).hom) eq.symm
    simpa only [S, CochainComplex.singleFunctor, single_map_f_self, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Preadditive.sub_comp, r, E, v] using eq'

end HodgeAtoms
