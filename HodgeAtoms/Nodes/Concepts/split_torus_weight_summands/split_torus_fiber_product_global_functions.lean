module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Global functions on `T ×_S U` for affine `U` are the group algebra on `Γ(U)`,
compatibly with Laurent monomials along the first projection and with pullback of
functions along the second projection. -/
theorem splitTorusFiberProductGlobalFunctions_tracked {S U : Scheme.{u}} (f : U ⟶ S)
    [IsAffine U] {r : ℕ} :
    ∃ e : Scheme.Γ.obj (op (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f)) ≃+*
        MonoidAlgebra Γ(U, ⊤) (Multiplicative (Fin r →₀ ℤ)),
      (∀ χ : Fin r → ℤ,
        e ((Scheme.Γ.map (pullback.fst (splitTorusOver S (ULift.{u} (Fin r))).X.hom f).op)
            (splitTorusMonomial S χ)) =
          MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm χ)) 1) ∧
      ∀ a : Γ(U, ⊤),
        e ((Scheme.Γ.map (pullback.snd (splitTorusOver S (ULift.{u} (Fin r))).X.hom f).op) a) =
          MonoidAlgebra.single 1 a := by
  classical
  have step : ∀ {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
      (y : Scheme.Γ.obj (op Z)),
      Scheme.Γ.map a.op (Scheme.Γ.map b.op y) = Scheme.Γ.map (a ≫ b).op y := by
    intro X Y Z a b y
    rw [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
  let ι := ULift.{u} (Fin r)
  let A : CommRingCat.{u} := Scheme.Γ.obj (op U)
  let intT := TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι
  let Λι := TauCeti.SplitTorus.characterGroup ι
  let eU : U ≅ Spec A := Scheme.isoSpec U
  let T := splitTorusOver S ι
  have hThom : T.X.hom = pullback.snd intT.X.hom (specULiftZIsTerminal.from S) := rfl
  -- The pullback pasting square `T ×_S U → Spec A`.
  have hsqTU : IsPullback (pullback.fst T.X.hom f) (pullback.snd T.X.hom f) T.X.hom f :=
    IsPullback.of_hasPullback _ _
  have hsqT : IsPullback (pullback.fst intT.X.hom (specULiftZIsTerminal.from S))
      (pullback.snd intT.X.hom (specULiftZIsTerminal.from S)) intT.X.hom
      (specULiftZIsTerminal.from S) := IsPullback.of_hasPullback _ _
  have hpaste1 : IsPullback (pullback.fst T.X.hom f ≫
        pullback.fst intT.X.hom (specULiftZIsTerminal.from S))
      (pullback.snd T.X.hom f) intT.X.hom (f ≫ specULiftZIsTerminal.from S) :=
    IsPullback.paste_horiz hsqTU hsqT
  have hpaste2 : IsPullback (pullback.fst T.X.hom f ≫
        pullback.fst intT.X.hom (specULiftZIsTerminal.from S))
      (pullback.snd T.X.hom f ≫ eU.hom) intT.X.hom
      (specULiftZIsTerminal.from (Spec A)) := by
    apply IsPullback.of_iso hpaste1 (Iso.refl _) (Iso.refl _) eU (Iso.refl _)
    · simp
    · simp
    · simp
    · exact specULiftZIsTerminal.hom_ext _ _
  let P2 := pullback intT.X.hom (specULiftZIsTerminal.from (Spec A))
  let φ : pullback T.X.hom f ≅ P2 :=
    hpaste2.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)
  have hφfst : φ.hom ≫ pullback.fst intT.X.hom (specULiftZIsTerminal.from (Spec A)) =
      pullback.fst T.X.hom f ≫ pullback.fst intT.X.hom (specULiftZIsTerminal.from S) :=
    IsPullback.isoIsPullback_hom_fst _ _ hpaste2 (IsPullback.of_hasPullback _ _)
  -- The Spec iso on the torus over `Spec A`.
  let σX : (splitTorusOver (Spec A) ι).X.left ≅ (TauCeti.SplitTorus.groupScheme A ι).X.left :=
    { hom := (splitTorusOverSpecIso A ι).hom.hom.hom.left
      inv := (splitTorusOverSpecIso A ι).inv.hom.hom.left
      hom_inv_id := by
        have h := congrArg
          (fun g : splitTorusOver (Spec A) ι ⟶ splitTorusOver (Spec A) ι =>
            g.hom.hom.left) (splitTorusOverSpecIso A ι).hom_inv_id
        simp only [Grp.comp_hom_hom, Over.comp_left] at h
        exact h
      inv_hom_id := by
        have h := congrArg
          (fun g : TauCeti.SplitTorus.groupScheme A ι ⟶ TauCeti.SplitTorus.groupScheme A ι =>
            g.hom.hom.left) (splitTorusOverSpecIso A ι).inv_hom_id
        simp only [Grp.comp_hom_hom, Over.comp_left] at h
        exact h }
  have hσXinv : σX.inv = (splitTorusOverSpecIso A ι).inv.hom.hom.left := rfl
  have hP2 : P2 = (splitTorusOver (Spec A) ι).X.left := rfl
  -- The finsupp equiv along `ULift.down`.
  let eF : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (Fin r →₀ ℤ) :=
    { toFun := Finsupp.mapDomain ULift.down
      invFun := Finsupp.mapDomain ULift.up
      left_inv := fun x => by
        rw [← Finsupp.mapDomain_comp]
        have hcomp : (ULift.up ∘ ULift.down : ULift.{u} (Fin r) → ULift.{u} (Fin r)) = id := by
          funext ⟨i⟩
          rfl
        rw [hcomp, Finsupp.mapDomain_id]
      right_inv := fun x => by
        rw [← Finsupp.mapDomain_comp]
        have hcomp : (ULift.down ∘ ULift.up : Fin r → Fin r) = id := by
          funext i
          rfl
        rw [hcomp, Finsupp.mapDomain_id]
      map_add' := fun x y => Finsupp.mapDomain_add }
  let eMul : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ≃* Multiplicative (Fin r →₀ ℤ) :=
    AddEquiv.toMultiplicative eF
  -- The chain of commutative-ring isomorphisms.
  let E : Scheme.Γ.obj (op (pullback T.X.hom f)) ≅
      CommRingCat.of (MonoidAlgebra A Λι) :=
    (Scheme.Γ.mapIso φ.symm.op) ≪≫ (Scheme.Γ.mapIso σX.symm.op) ≪≫
      (Scheme.Γ.mapIso (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).symm.op) ≪≫
      (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra A Λι)))
  refine ⟨E.commRingCatIsoToRingEquiv.trans
    (MonoidAlgebra.domCongr (↥A) (↥A) eMul).toRingEquiv, fun χ => ?_, fun a => ?_⟩
  -- The monomial on the integral torus.
  let χ' : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) :=
    TauCeti.SplitTorus.weightCharacter (fun i : ULift.{u} (Fin r) => χ i.down)
  let w0 : Scheme.Γ.obj (op (Spec (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ) Λι)))) :=
    (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ) Λι))).inv
      (MonoidAlgebra.single χ' 1)
  have hmInt : splitTorusMonomial S χ =
      Scheme.Γ.map (pullback.fst intT.X.hom (specULiftZIsTerminal.from S)).op
        (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
          w0) := rfl
  have hstep1 : (Scheme.Γ.mapIso φ.symm.op).hom
        ((Scheme.Γ.map (pullback.fst T.X.hom f).op) (splitTorusMonomial S χ)) =
      Scheme.Γ.map (pullback.fst intT.X.hom (specULiftZIsTerminal.from (Spec A))).op
        (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
          w0) := by
    have h2 : (φ.inv ≫ pullback.fst T.X.hom f) ≫
        pullback.fst intT.X.hom (specULiftZIsTerminal.from S) =
        pullback.fst intT.X.hom (specULiftZIsTerminal.from (Spec A)) := by
      have h3 := congrArg (φ.inv ≫ ·) hφfst
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h3
      exact (Category.assoc φ.inv _ _).trans h3.symm
    have h1 : (Scheme.Γ.mapIso φ.symm.op).hom =
        Scheme.Γ.map φ.inv.op := rfl
    calc (Scheme.Γ.mapIso φ.symm.op).hom
          ((Scheme.Γ.map (pullback.fst T.X.hom f).op) (splitTorusMonomial S χ))
        = Scheme.Γ.map φ.inv.op (Scheme.Γ.map (pullback.fst T.X.hom f).op
            (Scheme.Γ.map (pullback.fst intT.X.hom (specULiftZIsTerminal.from S)).op
              (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
                w0))) := by rw [h1, hmInt]
      _ = Scheme.Γ.map (φ.inv ≫ pullback.fst T.X.hom f).op
            (Scheme.Γ.map (pullback.fst intT.X.hom (specULiftZIsTerminal.from S)).op
              (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
                w0)) := step _ _ _
      _ = Scheme.Γ.map ((φ.inv ≫ pullback.fst T.X.hom f) ≫
            pullback.fst intT.X.hom (specULiftZIsTerminal.from S)).op
            (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
              w0) := step _ _ _
      _ = Scheme.Γ.map (((φ.inv ≫ pullback.fst T.X.hom f) ≫
            pullback.fst intT.X.hom (specULiftZIsTerminal.from S)) ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
            w0 := step _ _ _
      _ = Scheme.Γ.map (pullback.fst intT.X.hom (specULiftZIsTerminal.from (Spec A)) ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
            w0 := by rw [h2]
      _ = Scheme.Γ.map (pullback.fst intT.X.hom (specULiftZIsTerminal.from (Spec A))).op
            (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
              w0) := (step _ _ _).symm
  have hstep2 : (Scheme.Γ.mapIso σX.symm.op).hom
        (Scheme.Γ.map (pullback.fst intT.X.hom (specULiftZIsTerminal.from (Spec A))).op
          (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
            w0)) =
      Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).op
        (Scheme.Γ.map (Spec.map (CommRingCat.ofHom
          (MonoidAlgebra.mapRingHom _
            ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).op w0) := by
    have h2' : ((splitTorusOverSpecIso A ι).inv.hom.hom.left ≫
          pullback.fst intT.X.hom (specULiftZIsTerminal.from (Spec A))) ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι) =
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι) ≫
          Spec.map (CommRingCat.ofHom
            (MonoidAlgebra.mapRingHom (↑Λι)
              ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom))) := by
      exact splitTorusOverSpecIso_inv_fst_eqToHom A ι
    have h1 : (Scheme.Γ.mapIso σX.symm.op).hom = Scheme.Γ.map σX.inv.op := rfl
    calc (Scheme.Γ.mapIso σX.symm.op).hom
          (Scheme.Γ.map (pullback.fst intT.X.hom (specULiftZIsTerminal.from (Spec A))).op
            (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
              w0))
        = Scheme.Γ.map (splitTorusOverSpecIso A ι).inv.hom.hom.left.op
            (Scheme.Γ.map (pullback.fst intT.X.hom (specULiftZIsTerminal.from (Spec A))).op
              (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
                w0)) := by rw [h1, hσXinv]
      _ = Scheme.Γ.map ((splitTorusOverSpecIso A ι).inv.hom.hom.left ≫
            pullback.fst intT.X.hom (specULiftZIsTerminal.from (Spec A))).op
            (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
              w0) := step _ _ _
      _ = Scheme.Γ.map (((splitTorusOverSpecIso A ι).inv.hom.hom.left ≫
            pullback.fst intT.X.hom (specULiftZIsTerminal.from (Spec A))) ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ) Λι)).op
            w0 := step _ _ _
      _ = Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι) ≫
            Spec.map (CommRingCat.ofHom
              (MonoidAlgebra.mapRingHom (↑Λι)
                ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).op
            w0 := by rw [h2']
      _ = Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).op
            (Scheme.Γ.map (Spec.map (CommRingCat.ofHom
              (MonoidAlgebra.mapRingHom _
                ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).op w0) := (step _ _ _).symm
  have hstep3 : (Scheme.Γ.mapIso (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).symm.op).hom
        (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).op
          (Scheme.Γ.map (Spec.map (CommRingCat.ofHom
            (MonoidAlgebra.mapRingHom _
              ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).op w0)) =
      Scheme.Γ.map (Spec.map (CommRingCat.ofHom
        (MonoidAlgebra.mapRingHom _
          ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).op w0 := by
    have hEqid : eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι).symm ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι) = 𝟙 _ := by
      have h3 := (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).inv_hom_id
      simpa using h3
    have hId : (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι).symm ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)) ≫
        Spec.map (CommRingCat.ofHom
          (MonoidAlgebra.mapRingHom (↑Λι)
            ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom))) =
      Spec.map (CommRingCat.ofHom
        (MonoidAlgebra.mapRingHom (↑Λι)
          ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom))) := by
      rw [hEqid, Category.id_comp]
    have h1 : (Scheme.Γ.mapIso (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).symm.op).hom =
        Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι).symm).op := rfl
    calc (Scheme.Γ.mapIso (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).symm.op).hom
          (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).op
            (Scheme.Γ.map (Spec.map (CommRingCat.ofHom
              (MonoidAlgebra.mapRingHom _
                ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).op w0))
        = Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι).symm).op
            (Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).op
              (Scheme.Γ.map (Spec.map (CommRingCat.ofHom
                (MonoidAlgebra.mapRingHom _
                  ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).op w0)) := by rw [h1]
      _ = Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι).symm ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).op
            (Scheme.Γ.map (Spec.map (CommRingCat.ofHom
              (MonoidAlgebra.mapRingHom _
                ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).op w0) := step _ _ _
      _ = Scheme.Γ.map ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι).symm ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)) ≫
            Spec.map (CommRingCat.ofHom
              (MonoidAlgebra.mapRingHom (↑Λι)
                ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).op
            w0 := step _ _ _
      _ = Scheme.Γ.map (Spec.map (CommRingCat.ofHom
            (MonoidAlgebra.mapRingHom _
              ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).op w0 := by rw [hId]
  have hΓnat : (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra A Λι))).hom
        (Scheme.Γ.map (Spec.map (CommRingCat.ofHom
          (MonoidAlgebra.mapRingHom _
            ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).op w0) =
      MonoidAlgebra.single χ' 1 := by
    have hnat := Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (MonoidAlgebra.mapRingHom (↑Λι)
        ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)) :
        CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ) Λι) ⟶
          CommRingCat.of (MonoidAlgebra A Λι))
    have hw0 : (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ) Λι))).hom w0 =
        MonoidAlgebra.single χ' 1 := by
      have hinv := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ) Λι))).inv_hom_id
        (MonoidAlgebra.single χ' (1 : ULift.{u} ℤ))
      simpa [w0] using hinv
    have h2 := ConcreteCategory.congr_hom hnat w0
    have h2' : (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra A Λι))).hom
        ((Spec.map (CommRingCat.ofHom
          (MonoidAlgebra.mapRingHom (↑Λι)
            ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).appTop w0) =
      (MonoidAlgebra.mapRingHom (↑Λι)
        ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom))
        ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ) Λι))).hom w0) := h2
    show (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra A Λι))).hom
        ((Spec.map (CommRingCat.ofHom
          (MonoidAlgebra.mapRingHom (↑Λι)
            ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)))).appTop w0) =
      MonoidAlgebra.single χ' 1
    rw [h2', hw0, MonoidAlgebra.mapRingHom_single]
    simp
  have hmain : E.hom ((Scheme.Γ.map (pullback.fst T.X.hom f).op) (splitTorusMonomial S χ)) =
      MonoidAlgebra.single χ' 1 := by
    calc E.hom ((Scheme.Γ.map (pullback.fst T.X.hom f).op) (splitTorusMonomial S χ))
        = (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra A Λι))).hom
            ((Scheme.Γ.mapIso (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).symm.op).hom
              ((Scheme.Γ.mapIso σX.symm.op).hom
                ((Scheme.Γ.mapIso φ.symm.op).hom
                  ((Scheme.Γ.map (pullback.fst T.X.hom f).op) (splitTorusMonomial S χ))))) := rfl
      _ = MonoidAlgebra.single χ' 1 := by rw [hstep1, hstep2, hstep3, hΓnat]
  have heF : eF (Finsupp.equivFunOnFinite.symm
        (fun i : ULift.{u} (Fin r) => χ i.down)) =
      Finsupp.equivFunOnFinite.symm χ := by
    ext j
    show Finsupp.mapDomain ULift.down
        (Finsupp.equivFunOnFinite.symm (fun i : ULift.{u} (Fin r) => χ i.down)) j = χ j
    rw [Finsupp.mapDomain_apply]
    show Finset.sum (Finsupp.equivFunOnFinite.symm
          (fun i : ULift.{u} (Fin r) => χ i.down)).support
        (fun a => (Finsupp.single a.down
          ((Finsupp.equivFunOnFinite.symm (fun i : ULift.{u} (Fin r) => χ i.down)) a)) j) = χ j
    rw [Finset.sum_eq_single (ULift.up j)]
    · simp
    · intro b _ hb
      by_cases hb2 : b.down = j
      · exfalso
        apply hb
        cases b with
        | up b => exact congrArg ULift.up hb2
      · simp [Ne.symm hb2]
    · intro hmem
      have hv0 : (Finsupp.equivFunOnFinite.symm
          (fun i : ULift.{u} (Fin r) => χ i.down)) (ULift.up j) = 0 :=
        Finsupp.notMem_support_iff.mp hmem
      simp [hv0]
  have heMulχ' : eMul χ' =
      Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm χ) := by
    have hχ'eq : eMul χ' = Multiplicative.ofAdd (eF (Finsupp.equivFunOnFinite.symm
        (fun i : ULift.{u} (Fin r) => χ i.down))) := by
      simp [χ', eMul, TauCeti.SplitTorus.weightCharacter_def]
    rw [hχ'eq, heF]
  show (MonoidAlgebra.domCongr (↥A) (↥A) eMul).toRingEquiv
      (E.commRingCatIsoToRingEquiv ((Scheme.Γ.map (pullback.fst T.X.hom f).op)
        (splitTorusMonomial S χ))) = _
  have hEapply : E.commRingCatIsoToRingEquiv
        ((Scheme.Γ.map (pullback.fst T.X.hom f).op) (splitTorusMonomial S χ)) =
      MonoidAlgebra.single χ' 1 := hmain
  rw [hEapply]
  simp [MonoidAlgebra.domCongr_single, heMulχ']
  rfl
  -- The pullback of a function from `U` along the second projection.
  have hφsnd : φ.hom ≫ pullback.snd intT.X.hom (specULiftZIsTerminal.from (Spec A)) =
      pullback.snd T.X.hom f ≫ eU.hom :=
    IsPullback.isoIsPullback_hom_snd _ _ hpaste2 (IsPullback.of_hasPullback _ _)
  have hsnd1 : (Scheme.Γ.mapIso φ.symm.op).hom
        ((Scheme.Γ.map (pullback.snd T.X.hom f).op) a) =
      Scheme.Γ.map (pullback.snd intT.X.hom (specULiftZIsTerminal.from (Spec A))).op
        (Scheme.Γ.map eU.inv.op a) := by
    have h2 : φ.inv ≫ pullback.snd T.X.hom f =
        pullback.snd intT.X.hom (specULiftZIsTerminal.from (Spec A)) ≫ eU.inv := by
      refine (cancel_mono eU.hom).mp ?_
      rw [Category.assoc, ← hφsnd, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h1 : (Scheme.Γ.mapIso φ.symm.op).hom = Scheme.Γ.map φ.inv.op := rfl
    calc (Scheme.Γ.mapIso φ.symm.op).hom
          ((Scheme.Γ.map (pullback.snd T.X.hom f).op) a)
        = Scheme.Γ.map φ.inv.op ((Scheme.Γ.map (pullback.snd T.X.hom f).op) a) := by
          rw [h1]
      _ = Scheme.Γ.map (φ.inv ≫ pullback.snd T.X.hom f).op a := step _ _ _
      _ = Scheme.Γ.map (pullback.snd intT.X.hom (specULiftZIsTerminal.from (Spec A)) ≫
            eU.inv).op a := by rw [h2]
      _ = Scheme.Γ.map (pullback.snd intT.X.hom (specULiftZIsTerminal.from (Spec A))).op
            (Scheme.Γ.map eU.inv.op a) := (step _ _ _).symm
  have hsnd2 : (Scheme.Γ.mapIso σX.symm.op).hom
        (Scheme.Γ.map (pullback.snd intT.X.hom (specULiftZIsTerminal.from (Spec A))).op
          (Scheme.Γ.map eU.inv.op a)) =
      Scheme.Γ.map (TauCeti.DiagonalizableGroup.groupScheme A Λι).X.hom.op
        (Scheme.Γ.map eU.inv.op a) := by
    have hσ : σX.inv ≫ pullback.snd intT.X.hom (specULiftZIsTerminal.from (Spec A)) =
        (TauCeti.DiagonalizableGroup.groupScheme A Λι).X.hom := by
      rw [hσXinv]
      exact Over.Hom.w (splitTorusOverSpecIso A ι).inv.hom.hom
    have h1 : (Scheme.Γ.mapIso σX.symm.op).hom = Scheme.Γ.map σX.inv.op := rfl
    calc (Scheme.Γ.mapIso σX.symm.op).hom
          (Scheme.Γ.map (pullback.snd intT.X.hom (specULiftZIsTerminal.from (Spec A))).op
            (Scheme.Γ.map eU.inv.op a))
        = Scheme.Γ.map σX.inv.op
            (Scheme.Γ.map (pullback.snd intT.X.hom (specULiftZIsTerminal.from (Spec A))).op
              (Scheme.Γ.map eU.inv.op a)) := by rw [h1]
      _ = Scheme.Γ.map (σX.inv ≫ pullback.snd intT.X.hom
            (specULiftZIsTerminal.from (Spec A))).op (Scheme.Γ.map eU.inv.op a) := step _ _ _
      _ = Scheme.Γ.map (TauCeti.DiagonalizableGroup.groupScheme A Λι).X.hom.op
            (Scheme.Γ.map eU.inv.op a) := by rw [hσ]
  have hcomp : eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι).symm ≫
        (TauCeti.DiagonalizableGroup.groupScheme A Λι).X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap A (MonoidAlgebra A Λι))) := by
    have eqirrel : ∀ {X Y : Scheme.{u}} (h1 h2 : X = Y),
        eqToHom h1 = eqToHom h2 := by
      intro X Y h1 h2
      cases h1
      cases h2
      rfl
    have key : ∀ {G : Grp (Over (Spec A))}
        (hG : G = (AlgebraicGeometry.hopfSpec A).obj
          (Opposite.op (TauCeti.DiagonalizableGroup.coordinateRing A Λι).obj))
        (hX : G.X.left = Spec (CommRingCat.of (MonoidAlgebra A Λι))),
        eqToHom hX.symm ≫ G.X.hom =
          Spec.map (CommRingCat.ofHom (algebraMap A (MonoidAlgebra A Λι))) := by
      intro G hG hX
      subst hG
      rw [TauCeti.hopfSpec_obj_X_hom, ← Category.assoc, eqToHom_trans]
      have hid : eqToHom (hX.symm.trans
          (TauCeti.hopfSpec_obj_X_left A
            (TauCeti.DiagonalizableGroup.coordinateRing A Λι).obj)) = 𝟙 _ :=
        eqirrel _ (rfl : Spec (CommRingCat.of (MonoidAlgebra A Λι)) =
          Spec (CommRingCat.of (MonoidAlgebra A Λι)))
      rw [hid, Category.id_comp]
    exact key (TauCeti.DiagonalizableGroup.groupScheme_def A Λι)
      (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)
  have hsnd3 : (Scheme.Γ.mapIso (eqToIso
        (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).symm.op).hom
        (Scheme.Γ.map (TauCeti.DiagonalizableGroup.groupScheme A Λι).X.hom.op
          (Scheme.Γ.map eU.inv.op a)) =
      Scheme.Γ.map (Spec.map (CommRingCat.ofHom (algebraMap A (MonoidAlgebra A Λι)))).op
        (Scheme.Γ.map eU.inv.op a) := by
    have h1 : (Scheme.Γ.mapIso (eqToIso
          (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).symm.op).hom =
        Scheme.Γ.map (eqToHom
          (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι).symm).op := rfl
    calc (Scheme.Γ.mapIso (eqToIso
            (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).symm.op).hom
          (Scheme.Γ.map (TauCeti.DiagonalizableGroup.groupScheme A Λι).X.hom.op
            (Scheme.Γ.map eU.inv.op a))
        = Scheme.Γ.map (eqToHom
            (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι).symm).op
            (Scheme.Γ.map (TauCeti.DiagonalizableGroup.groupScheme A Λι).X.hom.op
              (Scheme.Γ.map eU.inv.op a)) := by rw [h1]
      _ = Scheme.Γ.map (eqToHom
            (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι).symm ≫
            (TauCeti.DiagonalizableGroup.groupScheme A Λι).X.hom).op
            (Scheme.Γ.map eU.inv.op a) := step _ _ _
      _ = Scheme.Γ.map (Spec.map (CommRingCat.ofHom (algebraMap A (MonoidAlgebra A Λι)))).op
            (Scheme.Γ.map eU.inv.op a) := by rw [hcomp]
  have hsnd4 : (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra A Λι))).hom
        (Scheme.Γ.map (Spec.map (CommRingCat.ofHom (algebraMap A (MonoidAlgebra A Λι)))).op
          (Scheme.Γ.map eU.inv.op a)) =
      (MonoidAlgebra.single 1 a : MonoidAlgebra A Λι) := by
    have hnat := Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap A (MonoidAlgebra A Λι)))
    have hb : (Scheme.ΓSpecIso Γ(U, ⊤)).hom (Scheme.Γ.map eU.inv.op a) = a := by
      have hinv : (Scheme.isoSpec U).inv.appTop ≫ (Scheme.ΓSpecIso Γ(U, ⊤)).hom = 𝟙 _ := by
        rw [← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop,
          Scheme.toSpecΓ_isoSpec_inv, Scheme.Hom.id_appTop]
      have h := ConcreteCategory.congr_hom hinv a
      exact h
    have h2 := ConcreteCategory.congr_hom hnat (Scheme.Γ.map eU.inv.op a)
    have h2' : (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra A Λι))).hom
          ((Spec.map (CommRingCat.ofHom (algebraMap A (MonoidAlgebra A Λι)))).appTop
            (Scheme.Γ.map eU.inv.op a)) =
        algebraMap A (MonoidAlgebra A Λι)
          ((Scheme.ΓSpecIso Γ(U, ⊤)).hom (Scheme.Γ.map eU.inv.op a)) := h2
    show (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra A Λι))).hom
        ((Spec.map (CommRingCat.ofHom (algebraMap A (MonoidAlgebra A Λι)))).appTop
          (Scheme.Γ.map eU.inv.op a)) = (MonoidAlgebra.single 1 a : MonoidAlgebra A Λι)
    rw [h2', hb]
    simp [MonoidAlgebra.coe_algebraMap]
  have hmainSnd : E.hom ((Scheme.Γ.map (pullback.snd T.X.hom f).op) a) =
      (MonoidAlgebra.single 1 a : MonoidAlgebra A Λι) := by
    calc E.hom ((Scheme.Γ.map (pullback.snd T.X.hom f).op) a)
        = (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra A Λι))).hom
            ((Scheme.Γ.mapIso (eqToIso
                (TauCeti.DiagonalizableGroup.groupScheme_X_left A Λι)).symm.op).hom
              ((Scheme.Γ.mapIso σX.symm.op).hom
                ((Scheme.Γ.mapIso φ.symm.op).hom
                  ((Scheme.Γ.map (pullback.snd T.X.hom f).op) a)))) := rfl
      _ = (MonoidAlgebra.single 1 a : MonoidAlgebra A Λι) := by rw [hsnd1, hsnd2, hsnd3, hsnd4]
  show (MonoidAlgebra.domCongr (↥A) (↥A) eMul).toRingEquiv
      (E.commRingCatIsoToRingEquiv ((Scheme.Γ.map (pullback.snd T.X.hom f).op) a)) = _
  have hEapply : E.commRingCatIsoToRingEquiv
      ((Scheme.Γ.map (pullback.snd T.X.hom f).op) a) =
      (MonoidAlgebra.single 1 a : MonoidAlgebra A Λι) := hmainSnd
  rw [hEapply]
  show (MonoidAlgebra.domCongr (↥A) (↥A) eMul)
      (MonoidAlgebra.single 1 a : MonoidAlgebra A Λι) = _
  have h1 := MonoidAlgebra.domCongr_single (R := ↥A) (A := ↥A) eMul (1 : Λι) a
  rw [map_one] at h1
  exact h1

/-- Global functions on `T ×_S U` for affine `U` are the group algebra on `Γ(U)`,
compatibly with Laurent monomials. -/
@[blueprint "split_torus_fiber_product_global_functions"]
theorem splitTorusFiberProductGlobalFunctions {S U : Scheme.{u}} (f : U ⟶ S)
    [IsAffine U] {r : ℕ} :
    ∃ e : Scheme.Γ.obj (op (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f)) ≃+*
        MonoidAlgebra Γ(U, ⊤) (Multiplicative (Fin r →₀ ℤ)),
      ∀ χ : Fin r → ℤ,
        e ((Scheme.Γ.map (pullback.fst (splitTorusOver S (ULift.{u} (Fin r))).X.hom f).op)
            (splitTorusMonomial S χ)) =
          MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm χ)) 1 := by
  obtain ⟨e, hmono, -⟩ := splitTorusFiberProductGlobalFunctions_tracked (r := r) f
  exact ⟨e, hmono⟩

end HodgeAtoms
