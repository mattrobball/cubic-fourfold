module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotan_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotan_paste
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

set_option cleanup.letToHave false in
/-- The section of the cotangent map of a power, with its coordinates: on the `k`-th
coordinate it is the pulled back section of the factor, and the cotangent map of the power
restricts on the `k`-th coordinate to the pulled back cotangent map of the factor. -/
theorem bigJFixed_power_components (Y F : Over SC) [Smooth Y.hom] [Smooth F.hom] (i : F ⟶ Y)
    (PY : RelativeDmCotangentPresentation (sm Y.hom))
    (PF : RelativeDmCotangentPresentation (sm F.hom))
    (ci : (sm i.left ≫ sm Y.hom : rep F.left ⟶ rep SC) ≅ sm F.hom ≫ 𝟙 (rep SC))
    (σ : PF.cotangentObject (dm F.left) bas ⟶
      (dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj
        (PY.cotangentObject (dm Y.left) bas))
    (hσ : σ ≫ (RelativeDmCotangentDescent (dm Y.left) (dm F.left) bas bas (sm Y.hom) (sm F.hom) (sm i.left) (𝟙 _) (ci) PY PF).val = 𝟙 _)
    (n : ℕ) (J : schemePower F n ⟶ schemePower Y n)
    (hk : ∀ k : Fin n, (sm pr(F,n,k) ≫ sm i.left : rep (schemePower F n).left ⟶ rep Y.left) =
      sm J.left ≫ sm pr(Y,n,k))
    (LY : RelativeDmCotangentPresentation (sm (schemePower Y n).hom))
    (LF : RelativeDmCotangentPresentation (sm (schemePower F n).hom))
    (cJ : (sm J.left ≫ sm (schemePower Y n).hom : rep (schemePower F n).left ⟶ rep SC) ≅
      sm (schemePower F n).hom ≫ 𝟙 (rep SC)) :
    let epF := fun k : Fin n => (bigJFixed_cotan_cell pr(F,n,k) F.hom (schemePower F n).hom
      (WidePullback.π_arrow _ _)).some
    let epY := fun k : Fin n => (bigJFixed_cotan_cell pr(Y,n,k) Y.hom (schemePower Y n).hom
      (WidePullback.π_arrow _ _)).some
    let KY := PY.cotangentObject (dm Y.left) bas
    let uF := fun k : Fin n =>
      (RelativeDmCotangentDescent (dm F.left) (dm (schemePower F n).left) bas bas (sm F.hom) (sm (schemePower F n).hom) (sm pr(F,n,k)) (𝟙 _) (epF k) PF LF).val
    let uY := fun k : Fin n =>
      (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower Y n).left) bas bas (sm Y.hom) (sm (schemePower Y n).hom) (sm pr(Y,n,k)) (𝟙 _) (epY k) PY LY).val
    let DJ := (RelativeDmCotangentDescent (dm (schemePower Y n).left) (dm (schemePower F n).left) bas bas (sm (schemePower Y n).hom) (sm (schemePower F n).hom) (sm J.left) (𝟙 _) (cJ) LY LF).val
    let δ := (RelativeDmCotangentDescent (dm Y.left) (dm F.left) bas bas (sm Y.hom) (sm F.hom) (sm i.left) (𝟙 _) (ci) PY PF).val
    let θ := fun k : Fin n =>
      ((dmDerivedPullbackCompIso (sm i.left) (sm pr(F,n,k)) (dm Y.left) (dm F.left)
        (dm (schemePower F n).left)).app KY).symm ≪≫
      eqToIso (congrArg (fun c : rep (schemePower F n).left ⟶ rep Y.left =>
        (dmStackDerivedPullback c (dm Y.left) (dm (schemePower F n).left)).obj KY) (hk k)) ≪≫
      (dmDerivedPullbackCompIso (sm pr(Y,n,k)) (sm J.left) (dm Y.left) (dm (schemePower Y n).left)
        (dm (schemePower F n).left)).app KY
    ∃ s : LF.cotangentObject (dm (schemePower F n).left) bas ⟶
        (dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left)
          (dm (schemePower F n).left)).obj (LY.cotangentObject (dm (schemePower Y n).left) bas),
      s ≫ DJ = 𝟙 _ ∧
      (∀ k, uF k ≫ s =
        (dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).map σ ≫
        (θ k).hom ≫
        (dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).map (uY k)) ∧
      ∀ k, (θ k).hom ≫
        (dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).map (uY k) ≫ DJ =
        (dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).map δ ≫ uF k := by
  intro epF epY KY uF uY DJ δ θ
  have cell2 : ∀ {A B C : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C) (p : C ⟶ SC) (q : A ⟶ SC),
      (a ≫ b) ≫ p = q →
      Nonempty (((sm a ≫ sm b) ≫ sm p : rep A ⟶ rep SC) ≅ sm q ≫ 𝟙 (rep SC)) := by
    intro A B C a b p q h
    have c := bigJFixed_cotan_cell (a ≫ b) p q h
    rwa [schemeStackMap_comp_eq a b] at c
  have wJ : J.left ≫ (schemePower Y n).hom = (schemePower F n).hom := Over.w J
  have wi : i.left ≫ Y.hom = F.hom := Over.w i
  let e1 := fun k : Fin n => (cell2 J.left pr(Y,n,k) Y.hom (schemePower F n).hom
    ((Category.assoc _ _ _).trans ((congrArg (J.left ≫ ·) (WidePullback.π_arrow _ _)).trans wJ))).some
  let e2 := fun k : Fin n => (cell2 pr(F,n,k) i.left Y.hom (schemePower F n).hom
    (by rw [Category.assoc, wi]; exact WidePullback.π_arrow _ _)).some
  have h1 := fun k : Fin n => bigJFixed_cotan_paste (dm (schemePower F n).left) bas
    (p := Y.hom) (q := (schemePower Y n).hom) (k := sm (schemePower F n).hom) pr(Y,n,k) (sm J.left) (𝟙 (rep SC))
    (epY k) cJ (e1 k) PY LY LF
  have h2 := fun k : Fin n => bigJFixed_cotan_paste (dm (schemePower F n).left) bas
    (p := Y.hom) (q := F.hom) (k := sm (schemePower F n).hom) i.left (sm pr(F,n,k)) (𝟙 (rep SC))
    ci (epF k) (e2 k) PY PF LF
  have tr : ∀ (c c' : rep (schemePower F n).left ⟶ rep Y.left) (h : c = c')
      (ec : c ≫ sm Y.hom ≅ sm (schemePower F n).hom ≫ 𝟙 (rep SC))
      (ec' : c' ≫ sm Y.hom ≅ sm (schemePower F n).hom ≫ 𝟙 (rep SC)),
      eqToHom (congrArg (fun c : rep (schemePower F n).left ⟶ rep Y.left =>
        (dmStackDerivedPullback c (dm Y.left) (dm (schemePower F n).left)).obj KY) h) ≫
        (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower F n).left) bas bas (sm Y.hom) (sm (schemePower F n).hom) (c') (𝟙 _) (ec') PY LF).val =
        (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower F n).left) bas bas (sm Y.hom) (sm (schemePower F n).hom) (c) (𝟙 _) (ec) PY LF).val := by
    intro c c' h
    subst h
    intro ec ec'
    rw [schemeStack_cell_eq ec' ec]
    exact Category.id_comp _
  have hτ := fun k : Fin n => tr _ _ (hk k) (e2 k) (e1 k)
  let τ := fun k : Fin n => eqToHom (congrArg (fun c : rep (schemePower F n).left ⟶ rep Y.left =>
    (dmStackDerivedPullback c (dm Y.left) (dm (schemePower F n).left)).obj KY) (hk k))
  let m := fun k : Fin n =>
    (dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).map σ
  let dmap := fun k : Fin n =>
    (dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).map δ
  have hmd : ∀ k, m k ≫ dmap k = 𝟙 _ := fun k =>
    ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
      (congrArg (dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).map hσ)).trans
      (CategoryTheory.Functor.map_id _ _)
  let cinv := fun k : Fin n =>
    (dmDerivedPullbackCompIso (sm i.left) (sm pr(F,n,k)) (dm Y.left) (dm F.left)
      (dm (schemePower F n).left)).inv.app KY
  let chom := fun k : Fin n =>
    (dmDerivedPullbackCompIso (sm i.left) (sm pr(F,n,k)) (dm Y.left) (dm F.left)
      (dm (schemePower F n).left)).hom.app KY
  let c1 := fun k : Fin n =>
    (dmDerivedPullbackCompIso (sm pr(Y,n,k)) (sm J.left) (dm Y.left) (dm (schemePower Y n).left)
      (dm (schemePower F n).left)).hom.app KY
  let mapDY := fun k : Fin n =>
    (dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).map (uY k)
  let X1 := fun k : Fin n =>
    (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower F n).left) bas bas (sm Y.hom) (sm (schemePower F n).hom) (sm J.left ≫ sm pr(Y,n,k)) (𝟙 _) (e1 k) PY LF).val
  let X2 := fun k : Fin n =>
    (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower F n).left) bas bas (sm Y.hom) (sm (schemePower F n).hom) (sm pr(F,n,k) ≫ sm i.left) (𝟙 _) (e2 k) PY LF).val
  have hθ : ∀ k, (θ k).hom = cinv k ≫ τ k ≫ c1 k := fun k => rfl
  have hC2 : ∀ k, (θ k).hom ≫ mapDY k ≫ DJ = dmap k ≫ uF k := fun k =>
    calc (θ k).hom ≫ mapDY k ≫ DJ
        = (cinv k ≫ τ k ≫ c1 k) ≫ mapDY k ≫ DJ := congrArg (· ≫ mapDY k ≫ DJ) (hθ k)
      _ = cinv k ≫ τ k ≫ c1 k ≫ mapDY k ≫ DJ :=
          (Category.assoc _ _ _).trans (congrArg (cinv k ≫ ·) (Category.assoc _ _ _))
      _ = cinv k ≫ τ k ≫ X1 k := congrArg (fun z => cinv k ≫ τ k ≫ z) (h1 k).symm
      _ = cinv k ≫ X2 k := congrArg (cinv k ≫ ·) (hτ k)
      _ = cinv k ≫ chom k ≫ dmap k ≫ uF k := congrArg (cinv k ≫ ·) (h2 k)
      _ = dmap k ≫ uF k := Iso.inv_hom_id_app_assoc _ _ _
  let a := fun k : Fin n => m k ≫ (θ k).hom ≫ mapDY k
  have ha : ∀ k, a k ≫ DJ = uF k := fun k =>
    ((Category.assoc _ _ _).trans (congrArg (m k ≫ ·) ((Category.assoc _ _ _).trans (hC2 k)))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ uF k) (hmd k)).trans (Category.id_comp _)))
  obtain ⟨s, hs, -⟩ := bigJFixed_cotan_power F PF n LF epF (𝟭 _)
    ((dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).obj
      (LY.cotangentObject (dm (schemePower Y n).left) bas)) a
  obtain ⟨w, -, uniq⟩ := bigJFixed_cotan_power F PF n LF epF (𝟭 _)
    (LF.cotangentObject (dm (schemePower F n).left) bas) uF
  refine ⟨s, ?_, hs, hC2⟩
  exact (uniq (s ≫ DJ) fun k => by
    rw [← Category.assoc]
    exact (congrArg (· ≫ DJ) (hs k)).trans (ha k)).trans
    (uniq (𝟙 _) fun k => Category.comp_id _).symm

end HodgeAtoms
