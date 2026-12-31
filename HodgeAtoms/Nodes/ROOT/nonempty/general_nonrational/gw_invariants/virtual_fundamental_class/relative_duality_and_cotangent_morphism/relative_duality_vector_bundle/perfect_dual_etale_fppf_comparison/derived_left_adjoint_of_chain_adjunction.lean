module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Adjunction.Comma

@[expose] public noncomputable section

open CategoryTheory Limits DerivedCategory

namespace HodgeAtoms

universe w v u

/-- The K-injective universal arrow for a functor modelling a chain-level left adjoint:
maps into the derived category from the modelled functor factor uniquely through the
canonical map out of `Q.obj (H.obj I)`, for `I` a K-injective resolution of a
representative of the target. This is the universal property used to build the explicit
right adjoint in `derivedAdjunctionOfChainAdjunction`; it is a standalone theorem so
that the definition's term stays small. -/
@[blueprint "derived_left_adjoint_of_chain_adjunction.derivedChainAdjunction_existsUnique"]
theorem derivedChainAdjunction_existsUnique
    {A B : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    [Category.{v} B] [Abelian B] [HasDerivedCategory.{w} B]
    {T : CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    {H : CochainComplex B ℤ ⥤ CochainComplex A ℤ} (adj : T ⊣ H) [H.Additive]
    (F : DerivedCategory A ⥤ DerivedCategory B) (e : Q ⋙ F ≅ T ⋙ Q)
    (hT : ∀ K : CochainComplex A ℤ, HomologicalComplex.Acyclic K →
      HomologicalComplex.Acyclic (T.obj K))
    (hH : ∀ {X Y : CochainComplex B ℤ} (f : X ⟶ Y), Homotopy f 0 →
      Nonempty (Homotopy (H.map f) 0))
    (Y : DerivedCategory B) (I : CochainComplex B ℤ) (i : Q.objPreimage Y ⟶ I)
    [QuasiIso i] (hI : I.IsKInjective) (W : DerivedCategory A) (w : F.obj W ⟶ Y) :
    ∃! f : W ⟶ Q.obj (H.obj I), F.map f ≫ (e.hom.app _ ≫ Q.map (adj.counit.app I) ≫
      ((asIso (Q.map i)).symm ≪≫ Q.objObjPreimageIso Y).hom) = w := by
  have unit_eq : ∀ {K : CochainComplex A ℤ} {J : CochainComplex B ℤ} (f : K ⟶ H.obj J),
      f = adj.unit.app K ≫ H.map ((adj.homEquiv K J).symm f) := by
    intro K J f
    simp [Adjunction.homEquiv_counit]
  have hinj : ∀ J : CochainComplex B ℤ, J.IsKInjective → (H.obj J).IsKInjective := by
    intro J hJ
    refine ⟨fun {K} f hK => ?_⟩
    obtain ⟨h0⟩ := hJ.nonempty_homotopy_zero ((adj.homEquiv K J).symm f) (hT K hK)
    obtain ⟨h1⟩ := hH _ h0
    rw [unit_eq f]
    exact ⟨(h1.compLeft _).trans (Homotopy.ofEq (by simp))⟩
  have := hI
  have := hinj I hI
  let eY : Q.obj I ≅ Y := (asIso (Q.map i)).symm ≪≫ Q.objObjPreimageIso Y
  let ev : F.obj (Q.obj (H.obj I)) ⟶ Y :=
    e.hom.app _ ≫ Q.map (adj.counit.app I) ≫ eY.hom
  have nat : ∀ {Z : CochainComplex A ℤ} (g : Z ⟶ H.obj I),
      F.map (Q.map g) ≫ ev =
        e.hom.app Z ≫ Q.map ((adj.homEquiv Z I).symm g) ≫ eY.hom := by
    intro Z g
    have hnat := e.hom.naturality g
    dsimp at hnat
    simp only [ev, ← Category.assoc, hnat]
    simp [Adjunction.homEquiv_counit]
  let eW := Q.objObjPreimageIso W
  obtain ⟨h, hh⟩ := CochainComplex.IsKInjective.Q_map_surjective
    (T.obj (Q.objPreimage W)) I (e.inv.app _ ≫ F.map eW.hom ≫ w ≫ eY.inv)
  refine ⟨eW.inv ≫ Q.map (adj.homEquiv _ _ h), ?_, ?_⟩
  · show F.map (eW.inv ≫ Q.map (adj.homEquiv _ _ h)) ≫ ev = w
    have hnat := nat (adj.homEquiv _ _ h)
    simp only [Equiv.symm_apply_apply] at hnat
    rw [Functor.map_comp, Category.assoc, hnat, hh]
    simp [eW, eY]
  · intro f hf
    have hfree : ∀ f' : W ⟶ Q.obj (H.obj I), F.map f' ≫ ev = w →
        ∃ g : Q.objPreimage W ⟶ H.obj I, eW.hom ≫ f' = Q.map g ∧
          Q.map ((adj.homEquiv _ I).symm g) = Q.map h := by
      intro f' hf'
      obtain ⟨g, hg⟩ := CochainComplex.IsKInjective.Q_map_surjective
        (Q.objPreimage W) (H.obj I) (eW.hom ≫ f')
      refine ⟨g, hg.symm, ?_⟩
      have h2 := nat g
      rw [hg, Functor.map_comp, Category.assoc, hf'] at h2
      rw [hh, ← cancel_mono eY.hom, ← cancel_epi (e.hom.app _)]
      simpa using h2.symm
    obtain ⟨g₁, hg₁, hq₁⟩ := hfree f hf
    have hzero : Q.map ((adj.homEquiv _ I).symm g₁ - h) = 0 := by
      rw [Functor.map_sub, hq₁, sub_self]
    obtain ⟨h0⟩ := (CochainComplex.IsKInjective.Q_map_eq_zero_iff _).1 hzero
    obtain ⟨h1⟩ := hH _ h0
    have hdiff : g₁ - adj.homEquiv _ I h =
        adj.unit.app _ ≫ H.map ((adj.homEquiv _ I).symm g₁ - h) := by
      rw [Functor.map_sub, Preadditive.comp_sub, ← unit_eq g₁]
      simp [Adjunction.homEquiv_unit]
    have hnull : Q.map (g₁ - adj.homEquiv _ I h) = 0 := by
      refine (CochainComplex.IsKInjective.Q_map_eq_zero_iff _).2 ?_
      rw [hdiff]
      exact ⟨(h1.compLeft _).trans (Homotopy.ofEq (by simp))⟩
    rw [Functor.map_sub, sub_eq_zero] at hnull
    rw [← cancel_epi eW.hom, hg₁, hnull]
    simp [eW]

/-- The right adjoint to the derived model `F` is obtained by applying the functor
induced by `H` on homotopy categories to TauCeti's K-injective replacement and then
localizing. Its counit is induced by the chain adjunction and the replacement counit. -/
@[no_expose]
def derivedAdjunctionOfChainAdjunction
    {A B : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    [Category.{v} B] [Abelian B] [HasDerivedCategory.{w} B]
    [TauCeti.HasKInjectiveResolutions B]
    {T : CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    {H : CochainComplex B ℤ ⥤ CochainComplex A ℤ} (adj : T ⊣ H) [H.Additive]
    (F : DerivedCategory A ⥤ DerivedCategory B) (e : Q ⋙ F ≅ T ⋙ Q)
    (hT : ∀ K : CochainComplex A ℤ, HomologicalComplex.Acyclic K →
      HomologicalComplex.Acyclic (T.obj K))
    (hH : ∀ {X Y : CochainComplex B ℤ} (f : X ⟶ Y), Homotopy f 0 →
      Nonempty (Homotopy (H.map f) 0)) :
    Σ' G : DerivedCategory B ⥤ DerivedCategory A, F ⊣ G := by
  classical
  let qA := HomotopyCategory.quotient A (.up ℤ)
  let qB := HomotopyCategory.quotient B (.up ℤ)
  let R := TauCeti.kInjectiveReplacement B
  let aR := TauCeti.kInjectiveReplacementAdjunction B
  have hdesc (X Y : CochainComplex B ℤ) (f g : X ⟶ Y)
      (h : Nonempty (Homotopy f g)) : (H ⋙ qA).map f = (H ⋙ qA).map g := by
    obtain ⟨h⟩ := h
    have hzero : qB.map (f - g) = 0 := by
      rw [Functor.map_sub, HomotopyCategory.eq_of_homotopy f g h, sub_self]
    obtain ⟨h⟩ := hH _ ((HomotopyCategory.quotient_map_eq_zero_iff _).mp hzero).some
    have heq := (HomotopyCategory.quotient_map_eq_zero_iff (H.map (f - g))).mpr ⟨h⟩
    simpa only [Functor.map_sub, sub_eq_zero, Functor.comp_map] using heq
  let Hh := CategoryTheory.Quotient.lift (homotopic B (.up ℤ)) (H ⋙ qA) hdesc
  let G := R ⋙ Hh ⋙ Qh
  let qH : qB ⋙ Hh ≅ H ⋙ qA := CategoryTheory.Quotient.lift.isLift
    (homotopic B (.up ℤ)) (H ⋙ qA) hdesc
  let τ : qB ⋙ ((Hh ⋙ Qh) ⋙ F) ⟶ qB ⋙ Qh :=
    Functor.whiskerRight (Functor.whiskerRight qH.hom Qh) F ≫
    Functor.whiskerRight (Functor.whiskerLeft H (quotientCompQhIso A).hom) F ≫
    (Functor.associator H Q F).hom ≫ Functor.whiskerLeft H e.hom ≫
    (Functor.associator H T Q).inv ≫ Functor.whiskerRight adj.counit Q ≫
    Q.leftUnitor.hom ≫ (quotientCompQhIso B).inv
  let ν : (Hh ⋙ Qh) ⋙ F ⟶ Qh := CategoryTheory.Quotient.natTransLift _ τ
  let ε : G ⋙ F ⟶ 𝟭 (DerivedCategory B) :=
    Functor.whiskerLeft R ν ≫ aR.counit
  have hε (W : DerivedCategory A) (Y : DerivedCategory B) :
      Function.Bijective (fun f : W ⟶ G.obj Y => F.map f ≫ ε.app Y) := by
    let I : CochainComplex B ℤ := (R.obj Y).as
    have hI : I.IsKInjective :=
      TauCeti.isKInjective_kInjectiveReplacement_obj_as Y
    let j : Q.obj I ≅ Y := (quotientCompQhIso B).symm.app I ≪≫ asIso (aR.counit.app Y)
    let s : G.obj Y ≅ Q.obj (H.obj I) := (quotientCompQhIso A).app (H.obj I)
    obtain ⟨i, hi⟩ := CochainComplex.IsKInjective.Q_map_surjective (Q.objPreimage Y) I
      ((Q.objObjPreimageIso Y ≪≫ j.symm).hom)
    have : QuasiIso i := (isIso_Q_map_iff_quasiIso B i).mp (by
      rw [hi]
      infer_instance)
    have hj : ((asIso (Q.map i)).symm ≪≫ Q.objObjPreimageIso Y).hom = j.hom := by
      rw [← cancel_epi (Q.map i)]
      simp [hi]
    have hεapp : ε.app Y =
        F.map s.hom ≫ e.hom.app (H.obj I) ≫ Q.map (adj.counit.app I) ≫ j.hom := by
      have hν : ν.app (R.obj Y) = τ.app I :=
        CategoryTheory.Quotient.natTransLift_app _ _ _ τ I
      have hqH : qH.hom.app I = 𝟙 ((H ⋙ qA).obj I) :=
        CategoryTheory.Quotient.lift.isLift_hom (homotopic B (.up ℤ)) (H ⋙ qA) hdesc I
      simp [ε, hν, τ, hqH, s, j, Category.assoc]
      erw [Qh.map_id (qA.obj (H.obj I)), F.map_id, Category.id_comp]
    let ev : F.obj (Q.obj (H.obj I)) ⟶ Y :=
      e.hom.app (H.obj I) ≫ Q.map (adj.counit.app I) ≫ j.hom
    have hcomp (f : W ⟶ G.obj Y) :
        F.map f ≫ ε.app Y = F.map (f ≫ s.hom) ≫ ev := by
      simp only [ev, hεapp, Functor.map_comp, Category.assoc]
    have huniv (g : F.obj W ⟶ Y) :
        ∃! k : W ⟶ Q.obj (H.obj I), F.map k ≫ ev = g := by
      simpa only [ev, hj] using derivedChainAdjunction_existsUnique
        adj F e hT hH Y I i hI W g
    constructor
    · intro f f' h
      have heq := (hcomp f).symm.trans (h.trans (hcomp f'))
      obtain ⟨k, _, hk⟩ := huniv (F.map (f' ≫ s.hom) ≫ ev)
      exact (cancel_mono s.hom).mp ((hk _ heq).trans (hk _ rfl).symm)
    · intro g
      obtain ⟨k, hk, _⟩ := huniv g
      refine ⟨k ≫ s.inv, ?_⟩
      change F.map (k ≫ s.inv) ≫ ε.app Y = g
      rw [hcomp]
      simpa using hk
  let E (W : DerivedCategory A) (Y : DerivedCategory B) := Equiv.ofBijective _ (hε W Y)
  refine ⟨G, Adjunction.mkOfHomEquiv
    { homEquiv := fun W Y => (E W Y).symm
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }⟩
  · intro W' W Y f g
    change F.map (f ≫ g) ≫ ε.app Y = F.map f ≫ F.map g ≫ ε.app Y
    rw [Functor.map_comp, Category.assoc]
  · intro W Y Y' f g
    apply (E W Y').injective
    rw [Equiv.apply_symm_apply]
    have hn := ε.naturality g
    dsimp only [Functor.comp_map, Functor.id_map] at hn
    change f ≫ g = F.map ((E W Y).symm f ≫ G.map g) ≫ ε.app Y'
    rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc]
    exact congrArg (· ≫ g) ((E W Y).apply_symm_apply f).symm

/-- A chain-level adjunction whose left adjoint preserves acyclic complexes and whose right
adjoint preserves null-homotopic maps makes any functor modelling the left adjoint on the
derived category a left adjoint, when K-injective resolutions exist in the target. -/
@[blueprint "derived_left_adjoint_of_chain_adjunction"]
theorem derivedLeftAdjointOfChainAdjunction
    {A B : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    [Category.{v} B] [Abelian B] [HasDerivedCategory.{w} B]
    [TauCeti.HasKInjectiveResolutions B]
    {T : CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    {H : CochainComplex B ℤ ⥤ CochainComplex A ℤ} (adj : T ⊣ H) [H.Additive]
    (F : DerivedCategory A ⥤ DerivedCategory B) (e : Q ⋙ F ≅ T ⋙ Q)
    (hT : ∀ K : CochainComplex A ℤ, HomologicalComplex.Acyclic K →
      HomologicalComplex.Acyclic (T.obj K))
    (hH : ∀ {X Y : CochainComplex B ℤ} (f : X ⟶ Y), Homotopy f 0 →
      Nonempty (Homotopy (H.map f) 0)) :
    F.IsLeftAdjoint := by
  obtain ⟨G, adjG⟩ := derivedAdjunctionOfChainAdjunction adj F e hT hH
  exact ⟨G, ⟨adjG⟩⟩

end HodgeAtoms
