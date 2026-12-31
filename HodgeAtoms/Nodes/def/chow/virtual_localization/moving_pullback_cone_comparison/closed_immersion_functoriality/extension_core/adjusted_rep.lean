module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public section
open CategoryTheory HomologicalComplex DerivedCategory
namespace HodgeAtoms.Stack
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F : A ⥤ B} [F.Additive] {K L : CochainComplex A ℤ}

theorem coneSpecialization_adjustedRep [HasDerivedCategory A] [HasDerivedCategory B]
    {G : DerivedCategory A ⥤ DerivedCategory B}
    {α : Q ⋙ G ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q}
    (ι : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) (hι : ι.hom = α)
    (κ : K ≅ L) {T : DerivedCategory A} (ψ : Q.obj L ⟶ T) {J : B}
    (δ : G.obj T ⟶ (DerivedCategory.singleFunctor B (-1)).obj J)
    {v v' : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶
      (CochainComplex.singleFunctor B (-1)).obj J}
    (hv : Q.map v = (ι.app L).inv ≫ G.map ψ ≫ δ ≫ (singleFunctorIsoCompQ B (-1)).hom.app J)
    (h : Nonempty (Homotopy v' v)) :
    let γ := v'.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) J).hom
    RepresentsInDegree F G α (-1) K J (G.map (Q.map κ.hom ≫ ψ) ≫ δ)
      (F.map (κ.hom.f (-1)) ≫ γ) := by
  intro γ
  have hr : RepresentsInDegree F G α (-1) L J (G.map ψ ≫ δ) γ := by
    refine (representsInDegree_iff ..).mpr ⟨v',?_,rfl⟩
    rw [← hι,Q_map_eq_of_homotopy B h.some,hv]
    simp only [Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
    exact ((ι.app L).hom_inv_id_assoc _).symm
  rw [Functor.map_comp,Category.assoc]
  exact hr.map_comp κ.hom

theorem coneSpecialization_adjustedEpi (f : K ⟶ L) {P C : A} (g : L.X (-1) ⟶ P)
    (hg : ∀ n, (ComplexShape.up ℤ).Rel n (-1) → (F.mapHomologicalComplex (ComplexShape.up ℤ) |>.obj L).d n (-1) ≫ F.map g = 0)
    (l : P ⟶ C) [Epi (F.map (g ≫ l))] {I J : B}
    (i : I ⟶ J) (q : J ⟶ F.obj C) (w : i ≫ q = 0) (ex : (ShortComplex.mk i q w).Exact) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let S := CochainComplex.singleFunctor B (-1)
    ∀ (u : R.obj K ⟶ S.obj I) (v : R.obj L ⟶ S.obj J),
      Epi (u.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) I).hom) →
      R.map f ≫ v = u ≫ S.map i →
      v ≫ S.map q = mkHomToSingle (F.map g) hg ≫ S.map (F.map l) →
      let γ := v.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) J).hom
      Epi γ ∧ F.map (f.f (-1)) ≫ γ =
        (u.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) I).hom) ≫ i ∧
        γ ≫ q = F.map (g ≫ l) := by
  intro R S u v hu hf hq γ
  let a := u.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) I).hom
  have h₁ : F.map (f.f (-1)) ≫ γ = a ≫ i := by
    have e := congr_hom hf (-1)
    simp only [comp_f,R,S,CochainComplex.singleFunctor,single_map_f_self,
      Functor.mapHomologicalComplex_map_f] at e
    unfold γ a
    rw [← Category.assoc,e,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc]
  have h₂ : γ ≫ q = F.map (g ≫ l) := by
    have e := congr_hom hq (-1)
    simp only [comp_f,S,CochainComplex.singleFunctor,single_map_f_self,mkHomToSingle_f,
      Category.assoc,Iso.inv_hom_id_assoc] at e
    unfold γ
    rw [Functor.map_comp,Category.assoc]
    apply (cancel_mono (singleObjXSelf (ComplexShape.up ℤ) (-1) (F.obj C)).inv).mp
    simpa only [Category.assoc] using e
  refine ⟨?_,h₁,h₂⟩
  have : Epi (γ ≫ q) := by rw [h₂]; infer_instance
  have : Epi q := epi_of_epi γ q
  have z : F.map (f.f (-1)) ≫ F.map (g ≫ l) = 0 := by
    rw [← h₂,← Category.assoc,h₁,Category.assoc,w,Limits.comp_zero]
  let t : ShortComplex.mk _ _ z ⟶ ShortComplex.mk i q w :=
    ⟨a,γ,𝟙 _,h₁.symm,by simpa using h₂⟩
  exact ShortComplex.epi_τ₂_of_exact_of_epi t ex
end HodgeAtoms.Stack
