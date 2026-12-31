module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ordered_cech_complex.degree_iso
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti.CategoryTheory

namespace HodgeAtoms

/-- Let `f : Z ⟶ X` be continuous, `F` and `Q` presheaves of abelian groups on `X` and `Z`,
`α : F ⟶ f_* Q`, and `U` a finite family of opens of `X`. The degree `q` map of ordered Čech groups
given on each increasing tuple `t` by `α` followed by restriction to `⋂ f⁻¹ U (t j)` is the
composite of the alternating extension to the full Čech complex, the full Čech map of `α`, and
restriction to increasing tuples. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.ordered_cech_degree_square"]
theorem orderedCechDegreeSquare {X Z : TopCat.{0}} (f : Z ⟶ X)
    (F : X.Presheaf AddCommGrpCat.{0}) (Q : Z.Presheaf AddCommGrpCat.{0})
    (α : F ⟶ (Opens.map f).op ⋙ Q) {m : ℕ} (U : Fin m → Opens X)
    (hG : ∀ (n : ℕ) (x : Fin (n + 1) → Fin m),
      IsIso (piComparison (Opens.map f) fun j ↦ U (x j)))
    (q : ℕ)
    (c : ∀ t : Fin (q + 1) ↪o Fin m, F.obj (op (⨅ j, U (t j))) →+
      Q.obj (op (⨅ j, (Opens.map f).obj (U (t j)))))
    (r : ∀ t : Fin (q + 1) ↪o Fin m,
      (⨅ j, (Opens.map f).obj (U (t j))) ⟶ (Opens.map f).obj (⨅ j, U (t j)))
    (hc : ∀ t y, c t y = (Q.map (r t).op).hom ((α.app (op (⨅ j, U (t j)))).hom y)) :
    (orderedCechDegreeIso F U q).inv ≫
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun (y : ∀ t : Fin (q + 1) ↪o Fin m,
          F.obj (op (⨅ j, U (t j)))) t => c t (y t))
        (by intro a b; funext t; simp)) ≫
      (orderedCechDegreeIso Q (fun i => (Opens.map f).obj (U i)) q).hom =
    ((fromStrictMonoCechComplex U).app F ≫
      ((cechComplexFunctor U).map α ≫ (cechComplexCompIso (Opens.map f) U Q hG).inv) ≫
      (toStrictMonoCechComplex (fun i => (Opens.map f).obj (U i))).app Q).f q := by
  classical
  have comp_eq_comp_of_section : ∀ {A B S T : AddCommGrpCat.{0}} (h : A ⟶ B) (k : B ⟶ A)
      (_ : k ≫ h = 𝟙 B) (p : A ⟶ S) (p' : B ⟶ T) (u : S ⟶ T) (v : T ⟶ S)
      (_ : u ≫ v = 𝟙 S) (_ : h ≫ p' = p ≫ u), k ≫ p = p' ≫ v := by
    intro A B S T h k hk p p' u v huv hh
    calc k ≫ p = k ≫ p ≫ u ≫ v := by rw [huv, Category.comp_id]
      _ = k ≫ (h ≫ p') ≫ v := by rw [hh]; simp only [Category.assoc]
      _ = (k ≫ h) ≫ p' ≫ v := by simp only [Category.assoc]
      _ = p' ≫ v := by rw [hk, Category.id_comp]
  have comp_chain_four : ∀ {A B D E H S T W : AddCommGrpCat.{0}}
      (x : A ⟶ B) (y : B ⟶ D) (z : D ⟶ E) (w : E ⟶ H) (pH : H ⟶ S) (pE : E ⟶ S) (pD : D ⟶ T)
      (pB : B ⟶ W) (u : T ⟶ S) (v : W ⟶ T) (p : A ⟶ W)
      (_ : w ≫ pH = pE) (_ : z ≫ pE = pD ≫ u) (_ : y ≫ pD = pB ≫ v) (_ : x ≫ pB = p),
      (x ≫ (y ≫ z) ≫ w) ≫ pH = p ≫ v ≫ u := by
    intro A B D E H S T W x y z w pH pE pD pB u v p h₁ h₂ h₃ h₄
    calc (x ≫ (y ≫ z) ≫ w) ≫ pH = x ≫ y ≫ z ≫ w ≫ pH := by simp only [Category.assoc]
      _ = x ≫ y ≫ pD ≫ u := by rw [h₁, h₂]
      _ = x ≫ (y ≫ pD) ≫ u := by simp only [Category.assoc]
      _ = (x ≫ pB) ≫ v ≫ u := by rw [h₃]; simp only [Category.assoc]
      _ = p ≫ v ≫ u := by rw [h₄]
  let G := Opens.map f
  let iso := cechComplexCompIso G U Q hG
  have hinv : ∀ (a : Fin (q + 1) → Fin m)
      (ρ : (∏ᶜ fun j => G.obj (U (a j))) ⟶ G.obj (∏ᶜ fun j => U (a j))),
      iso.inv.f q ≫ Pi.π (fun b : Fin (q + 1) → Fin m => Q.obj (op (∏ᶜ fun j => G.obj (U (b j))))) a =
        Pi.π (fun b : Fin (q + 1) → Fin m => (G.op ⋙ Q).obj (op (∏ᶜ fun j => U (b j)))) a ≫
          Q.map ρ.op := by
    intro a ρ
    have hhom : iso.hom.f q ≫ Pi.π (fun b : Fin (q + 1) → Fin m =>
        (G.op ⋙ Q).obj (op (∏ᶜ fun j => U (b j)))) a =
        Pi.π (fun b : Fin (q + 1) → Fin m => Q.obj (op (∏ᶜ fun j => G.obj (U (b j))))) a ≫
          Q.map (Pi.lift fun j ↦ G.map (Pi.π (fun j ↦ U (a j)) j)).op :=
      cechComplexCompIso_hom_f_π G U Q hG q a
    have hcancel : iso.inv.f q ≫ iso.hom.f q = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, iso.inv_hom_id]; rfl
    have hid : Q.map (Pi.lift fun j ↦ G.map (Pi.π (fun j ↦ U (a j)) j)).op ≫ Q.map ρ.op =
        𝟙 _ := by
      rw [← Q.map_comp, ← op_comp, Subsingleton.elim (ρ ≫ Pi.lift _) (𝟙 _)]
      simp
    exact comp_eq_comp_of_section _ _ hcancel _ _ _ _ hid hhom
  have hto : (fromStrictMonoCechComplex U).app F ≫ (toStrictMonoCechComplex U).app F = 𝟙 _ := by
    rw [← NatTrans.comp_app, fromStrictMonoCechComplex_comp_toStrictMonoCechComplex,
      NatTrans.id_app]
  refine strictMonoCechComplexFunctor_obj_X_hom_ext _ _ fun a => ?_
  have hfrom : ((fromStrictMonoCechComplex U).app F).f q ≫ Pi.π _ a.1 =
      strictMonoCechComplexπ U F a := by
    have h2 : ((fromStrictMonoCechComplex U).app F).f q ≫
        ((toStrictMonoCechComplex U).app F).f q = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, hto]
      rfl
    exact (congrArg (((fromStrictMonoCechComplex U).app F).f q ≫ ·)
      (toStrictMonoCechComplex_app_f_π U F q a).symm).trans
        ((Category.assoc _ _ _).symm.trans (by rw [h2]; exact Category.id_comp _))
  let t : Fin (q + 1) ↪o Fin m := OrderEmbedding.ofStrictMono a.1 a.2
  let ρ := @inv _ _ _ _ (piComparison G fun j => U (a.1 j)) (hG q a.1)
  have hR : (((fromStrictMonoCechComplex U).app F ≫
      ((cechComplexFunctor U).map α ≫ (cechComplexCompIso (Opens.map f) U Q hG).inv) ≫
      (toStrictMonoCechComplex (fun i => (Opens.map f).obj (U i))).app Q).f q) ≫
        strictMonoCechComplexπ _ Q a =
      strictMonoCechComplexπ U F a ≫ α.app (op (∏ᶜ fun j => U (a.1 j))) ≫ Q.map ρ.op := by
    exact comp_chain_four _ _ _ _ _ _ _ _ _ _ _
      (toStrictMonoCechComplex_app_f_π (fun i => (Opens.map f).obj (U i)) Q q a)
      (hinv a.1 ρ) (cechComplexFunctor_map_f_π U F α q a.1) hfrom
  rw [hR]
  let V : Fin m → Opens Z := fun i => (Opens.map f).obj (U i)
  let ρ₁ : (∏ᶜ fun j => V (a.1 j)) ⟶ ⨅ j, V (t j) :=
    homOfLE (le_iInf fun i => (Pi.π (fun j => V (a.1 j)) i).le)
  let σ : (⨅ j, U (t j)) ⟶ ∏ᶜ fun j => U (a.1 j) :=
    homOfLE (Pi.lift (fun j => homOfLE (iInf_le (fun i => U (t i)) j)) :
      (⨅ i, U (t i)) ⟶ ∏ᶜ fun j => U (t j)).le
  have hQ : (orderedCechDegreeIso Q V q).hom ≫ strictMonoCechComplexπ V Q a =
      AddCommGrpCat.ofHom (Pi.evalAddMonoidHom
        (fun t : Fin (q + 1) ↪o Fin m => Q.obj (op (⨅ i, V (t i)))) t) ≫ Q.map ρ₁.op :=
    strictMonoCechComplexLift_π _ _ _ _
  have hF : (orderedCechDegreeIso F U q).inv ≫ AddCommGrpCat.ofHom (Pi.evalAddMonoidHom
        (fun t : Fin (q + 1) ↪o Fin m => F.obj (op (⨅ i, U (t i)))) t) =
      strictMonoCechComplexπ U F a ≫ F.map σ.op := by
    ext x
    rfl
  have hc' : AddCommGrpCat.ofHom (c t) = α.app (op (⨅ j, U (t j))) ≫ Q.map (r t).op := by
    ext y
    exact hc t y
  have hnat := α.naturality σ.op
  have hthin : ((Opens.map f).op ⋙ Q).map σ.op ≫ Q.map (r t).op ≫ Q.map ρ₁.op = Q.map ρ.op := by
    change Q.map _ ≫ Q.map _ ≫ Q.map _ = _
    rw [← Q.map_comp, ← Q.map_comp]
    congr 1
  calc _ = (orderedCechDegreeIso F U q).inv ≫ AddCommGrpCat.ofHom (Pi.evalAddMonoidHom
          (fun t : Fin (q + 1) ↪o Fin m => F.obj (op (⨅ i, U (t i)))) t) ≫
          AddCommGrpCat.ofHom (c t) ≫ Q.map ρ₁.op := by
        simp only [Category.assoc]
        erw [hQ]
        refine congrArg ((orderedCechDegreeIso F U q).inv ≫ ·)
          (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y => ?_))
        rfl
    _ = strictMonoCechComplexπ U F a ≫ (F.map σ.op ≫ α.app (op (⨅ j, U (t j)))) ≫
          Q.map (r t).op ≫ Q.map ρ₁.op := by
        rw [← Category.assoc, hF, hc']
        simp only [Category.assoc]
    _ = _ := by
        rw [hnat]
        simp only [Category.assoc]
        rw [hthin]

end HodgeAtoms
