module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.instAdditiveSheafAddCommGrpCatΓ_hodgeAtoms_1
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.TotalComplex
import TauCeti.Algebra.Homology.TotalComplex.UpNat
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
import TauCeti.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations_public.instPreservesZeroMorphismsSheafAddCommGrpCatFunctorOppositeW

@[expose] public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex

namespace HodgeAtoms

universe w v u

set_option quotPrecheck false

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]

variable [HasFiniteProducts (WithTerminal C)] {ι : Type w}

attribute [local instance] _root_.HodgeAtoms.instTensorSignsNatUp_hodgeAtoms


attribute [local instance] siteCechTotalComplexShape
local notation "family" U => (WithTerminal.incl.obj ∘ U)

attribute [local instance] _root_.HodgeAtoms.instPreservesZeroMorphismsSheafAddCommGrpCatFunctorOppositeWithTerminalSiteCechPresheaf

private theorem siteCechTotalAugmentationMaps
    (U : ι → C) (F : Sheaf J AddCommGrpCat.{w}) (I : InjectiveResolution F) :
    let extension := siteCechPresheaf (J := J) (D := AddCommGrpCat.{w})
    let D := extension ⋙ cechComplexFunctor (family U)
    let B := HomologicalComplex₂.flip
      ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
    let S := ((Sheaf.Γ J AddCommGrpCat.{w}).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    let Tot := B.total (ComplexShape.up ℕ)
    ∃ (a : S ⟶ Tot) (b : D.obj F ⟶ Tot),
      (∀ q : ℕ, a.f q =
        (Limits.Pi.lift fun t : Fin 1 → ι =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ (family U ∘ t))).op) ≫
          B.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) ∧
      (∀ p : ℕ, b.f p =
        (D.map (I.ι.f 0)).f p ≫
          B.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) := by
  let extension := siteCechPresheaf (J := J) (D := AddCommGrpCat.{w})
  let D := extension ⋙ cechComplexFunctor (family U)
  let B := HomologicalComplex₂.flip
    ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
  let S := ((Sheaf.Γ J AddCommGrpCat.{w}).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let Tot := B.total (ComplexShape.up ℕ)
  -- The column-`0` coaugmentation `η : S ⟶ B.X 0`: in degree `q` it is the degree-zero
  -- Čech augmentation of the extension of `I^q`.
  let η : S ⟶ B.X 0 :=
    { f q := TauCeti.CategoryTheory.cechAugmentation₀ (family U) WithTerminal.starTerminal
        (extension.obj (I.cocomplex.X q))
      comm' := by
        rintro n _ rfl
        exact TauCeti.CategoryTheory.augmentation₀_naturality (family U)
          WithTerminal.starTerminal _ (extension.map (I.cocomplex.d n (n + 1))) }
  have hηf (q : ℕ) : η.f q =
      TauCeti.CategoryTheory.cechAugmentation₀ (family U) WithTerminal.starTerminal
        (extension.obj (I.cocomplex.X q)) := rfl
  have hη : η ≫ B.d 0 1 = 0 := by
    ext q : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, hηf q]
    exact TauCeti.CategoryTheory.cechAugmentation₀_comp_d (family U)
      WithTerminal.starTerminal _
  -- The map from the Čech complex of `F`: in degree `p` it is `D.map (I.ι.f 0)` followed
  -- by inclusion into bidegree `(p, 0)`.
  have hιd : I.ι.f 0 ≫ I.cocomplex.d 0 1 = 0 := by
    simp [HomologicalComplex.single_obj_d]
  let b : D.obj F ⟶ Tot :=
    { f p := (D.map (I.ι.f 0)).f p ≫ B.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)
      comm' := by
        rintro p _ rfl
        have h₁ : (D.obj F).d p (p + 1) ≫ (D.map (I.ι.f 0)).f (p + 1) =
            (D.map (I.ι.f 0)).f p ≫ (B.d p (p + 1)).f 0 := by
          have h := (D.map (I.ι.f 0)).comm p (p + 1)
          exact h.symm
        have h₂ : (D.map (I.ι.f 0)).f p ≫ (B.X p).d 0 1 = 0 := by
          have h : (D.map (I.ι.f 0)).f p ≫ (D.map (I.cocomplex.d 0 1)).f p = 0 := by
            rw [← HomologicalComplex.comp_f, ← Functor.map_comp, hιd]
            simp
          exact h
        rw [Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
          HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
          HomologicalComplex₂.d₁_eq B _ (ComplexShape.up_mk p (p + 1) rfl) 0 (p + 1)
            (by simp),
          HomologicalComplex₂.d₂_eq B _ p (ComplexShape.up_mk 0 1 rfl) (p + 1) (by simp)]
        simp [ComplexShape.ε₁_def, reassoc_of% h₁, reassoc_of% h₂] }
  refine ⟨B.totalCoaugmentation η hη, b, ?_, ?_⟩
  · intro q
    have haug : η.f q =
        Limits.Pi.lift (fun t : Fin 1 → ι =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ (family U ∘ t))).op) := by
      rw [hηf q]
      apply Limits.Pi.hom_ext
      intro t
      exact (TauCeti.CategoryTheory.cechAugmentation₀_comp_π (family U)
        WithTerminal.starTerminal (extension.obj (I.cocomplex.X q)) t).trans
        (Limits.Pi.lift_comp_π (fun t : Fin 1 → ι =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((family U) ∘ t))).op) t).symm
    rw [HomologicalComplex₂.totalCoaugmentation_f, haug]
    exact rfl
  · intro p
    rfl

private theorem siteCechTotalAugmentationQuasiIsoOfRows
    (U : ι → C) (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℕ)
    (hK : ∀ q : ℕ, QuasiIso (TauCeti.CategoryTheory.cechAugmentation (family U)
      WithTerminal.starTerminal
      ((siteCechPresheaf (J := J) (D := AddCommGrpCat.{w})).obj (K.X q)))) :
    let extension := siteCechPresheaf (J := J) (D := AddCommGrpCat.{w})
    let D := extension ⋙ cechComplexFunctor (family U)
    let B := HomologicalComplex₂.flip
      ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj K)
    let S := ((Sheaf.Γ J AddCommGrpCat.{w}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K
    let Tot := B.total (ComplexShape.up ℕ)
    ∀ (a : S ⟶ Tot),
      (∀ q : ℕ, a.f q =
        (Limits.Pi.lift fun t : Fin 1 → ι =>
          (extension.obj (K.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ (family U ∘ t))).op) ≫
          B.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) →
      QuasiIso a := by
  intro extension D B S _Tot a ha
  let η : S ⟶ B.X 0 :=
    { f q := TauCeti.CategoryTheory.cechAugmentation₀ (family U) WithTerminal.starTerminal
        (extension.obj (K.X q))
      comm' := by
        rintro n _ rfl
        exact TauCeti.CategoryTheory.augmentation₀_naturality (family U)
          WithTerminal.starTerminal _ (extension.map (K.d n (n + 1))) }
  have hηf (q : ℕ) : η.f q =
      TauCeti.CategoryTheory.cechAugmentation₀ (family U) WithTerminal.starTerminal
        (extension.obj (K.X q)) := rfl
  have hη : η ≫ B.d 0 1 = 0 := by
    ext q : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, hηf q]
    exact TauCeti.CategoryTheory.cechAugmentation₀_comp_d (family U)
      WithTerminal.starTerminal _
  have hrow (q : ℕ) : QuasiIso (B.rowCoaugmentation η hη q) := by
    have hmap : B.rowCoaugmentation η hη q =
        TauCeti.CategoryTheory.cechAugmentation (family U) WithTerminal.starTerminal
          (extension.obj (K.X q)) := by
      apply HomologicalComplex.from_single_hom_ext
      rw [HomologicalComplex₂.rowCoaugmentation_f_zero, hηf]
      apply Limits.Pi.hom_ext
      intro t
      exact (TauCeti.CategoryTheory.cechAugmentation₀_comp_π (family U)
          WithTerminal.starTerminal (extension.obj (K.X q)) t).trans
        (TauCeti.CategoryTheory.cechAugmentation_f_zero_comp_π (family U)
          WithTerminal.starTerminal (extension.obj (K.X q)) t).symm
    rw [hmap]
    exact hK q
  have htot : QuasiIso (B.totalCoaugmentation η hη) :=
    HomologicalComplex₂.quasiIso_totalCoaugmentation B η hη hrow
  have haug (q : ℕ) : η.f q =
      Limits.Pi.lift (fun t : Fin 1 → ι =>
        (extension.obj (K.X q)).map
          (WithTerminal.starTerminal.from (∏ᶜ (family U ∘ t))).op) := by
    rw [hηf q]
    apply Limits.Pi.hom_ext
    intro t
    exact (TauCeti.CategoryTheory.cechAugmentation₀_comp_π (family U)
      WithTerminal.starTerminal (extension.obj (K.X q)) t).trans
      (Limits.Pi.lift_comp_π (fun t : Fin 1 → ι =>
        (extension.obj (K.X q)).map
          (WithTerminal.starTerminal.from (∏ᶜ ((family U) ∘ t))).op) t).symm
  have haeq : a = B.totalCoaugmentation η hη := by
    ext q : 1
    rw [HomologicalComplex₂.totalCoaugmentation_f, ha q, haug q]
    rfl
  rw [haeq]
  exact htot

omit [HasFiniteProducts (WithTerminal C)] in
private theorem siteCechPresheaf_injective_obj (I : Sheaf J AddCommGrpCat.{w}) [Injective I] :
    Injective ((siteCechPresheaf (J := J) (D := AddCommGrpCat.{w})).obj I) := by
  have hIobj : Injective I.obj :=
    (sheafificationAdjunction J AddCommGrpCat.{w}).map_injective I inferInstance
  have ht {X Y : Cᵒᵖ} (s : X ⟶ Y) :
      (WithTerminal.starTerminal.from (WithTerminal.of X.unop)).op ≫
          WithTerminal.incl.op.map s =
        (WithTerminal.starTerminal.from (WithTerminal.of Y.unop)).op := by
    have h2 : ((WithTerminal.starTerminal.from (WithTerminal.of X.unop)).op ≫
          WithTerminal.incl.op.map s).unop =
        ((WithTerminal.starTerminal.from (WithTerminal.of Y.unop)).op).unop :=
      WithTerminal.starTerminal.hom_ext _ _
    exact congrArg Quiver.Hom.op h2
  refine ⟨?_⟩
  intro A B g f hf
  have : Mono (Functor.whiskerLeft WithTerminal.incl.op f) := by
    rw [NatTrans.mono_iff_mono_app]
    intro X
    show Mono (f.app (WithTerminal.incl.op.obj X))
    exact inferInstance
  obtain ⟨h0, hh0⟩ := hIobj.factors
    (Functor.whiskerLeft WithTerminal.incl.op g) (Functor.whiskerLeft WithTerminal.incl.op f)
  let c : Cone I.obj :=
    { pt := B.obj (Opposite.op WithTerminal.star)
      π :=
        { app := fun X => B.map (WithTerminal.starTerminal.from (WithTerminal.of X.unop)).op ≫
            h0.app X
          naturality := by
            intro X Y s
            show B.map (WithTerminal.starTerminal.from (WithTerminal.of Y.unop)).op ≫
                  h0.app Y =
                (B.map (WithTerminal.starTerminal.from (WithTerminal.of X.unop)).op ≫
                  h0.app X) ≫ I.obj.map s
            calc B.map (WithTerminal.starTerminal.from (WithTerminal.of Y.unop)).op ≫ h0.app Y
                = B.map ((WithTerminal.starTerminal.from (WithTerminal.of X.unop)).op ≫
                    WithTerminal.incl.op.map s) ≫ h0.app Y := by rw [ht s]
              _ = B.map (WithTerminal.starTerminal.from (WithTerminal.of X.unop)).op ≫
                    (B.map (WithTerminal.incl.op.map s) ≫ h0.app Y) := by
                  rw [Functor.map_comp, Category.assoc]
              _ = B.map (WithTerminal.starTerminal.from (WithTerminal.of X.unop)).op ≫
                    (h0.app X ≫ I.obj.map s) := by
                  rw [← h0.naturality s, Functor.comp_map]
              _ = (B.map (WithTerminal.starTerminal.from (WithTerminal.of X.unop)).op ≫
                    h0.app X) ≫ I.obj.map s := (Category.assoc _ _ _).symm } }
  let hstar := (Sheaf.isLimitConeΓ I).lift c
  have hfac (X : Cᵒᵖ) : hstar ≫ I.coneΓ.π.app X =
      B.map (WithTerminal.starTerminal.from (WithTerminal.of X.unop)).op ≫ h0.app X :=
    (Sheaf.isLimitConeΓ I).fac c X
  have hstar_ext : f.app (Opposite.op WithTerminal.star) ≫ hstar =
      g.app (Opposite.op WithTerminal.star) := by
    apply (Sheaf.isLimitConeΓ I).hom_ext
    intro X
    have hh : f.app (Opposite.op (WithTerminal.of X.unop)) ≫ h0.app X =
        g.app (Opposite.op (WithTerminal.of X.unop)) := congr_app hh0 X
    rw [Category.assoc, hfac X, ← Category.assoc, ← f.naturality, Category.assoc, hh]
    exact g.naturality _
  refine ⟨{ app := fun U => match U with
              | Opposite.op (WithTerminal.of X) => h0.app (Opposite.op X)
              | Opposite.op WithTerminal.star => hstar
            naturality := by
              intro U V k
              obtain ⟨U⟩ := U
              obtain ⟨V⟩ := V
              cases U <;> cases V
              · exact h0.naturality _
              · exact PEmpty.elim k.unop
              · have hk : k = (WithTerminal.starTerminal.from _).op := by
                  have h2 : k.unop = ((WithTerminal.starTerminal.from _).op).unop :=
                    WithTerminal.starTerminal.hom_ext _ _
                  exact congrArg Quiver.Hom.op h2
                rw [hk]
                exact (hfac _).symm
              · have hk : k = 𝟙 _ := by
                  have h2 : k.unop = (𝟙 _ : Opposite.op WithTerminal.star ⟶
                      Opposite.op WithTerminal.star).unop :=
                    WithTerminal.starTerminal.hom_ext _ _
                  exact congrArg Quiver.Hom.op h2
                rw [hk, _root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_id]
                exact (Category.id_comp _).trans (Category.comp_id _).symm }, ?_⟩
  apply NatTrans.ext
  funext U
  obtain ⟨U⟩ := U
  cases U
  · exact congr_app hh0 _
  · exact hstar_ext

/-- Public wrapper: the extension of an injective abelian sheaf to the category with a
freely adjoined terminal object is injective as a presheaf. -/
theorem siteCechPresheaf_injective_obj_public (I : Sheaf J AddCommGrpCat.{w}) [Injective I] :
    Injective ((siteCechPresheaf (J := J) (D := AddCommGrpCat.{w})).obj I) :=
  siteCechPresheaf_injective_obj I

private theorem siteCechPresheaf_cechAugmentation_quasiIsoAt_zero
    (U : ι → C) (hU : J.CoversTop U) (F : Sheaf J AddCommGrpCat.{w}) :
    QuasiIsoAt (TauCeti.CategoryTheory.cechAugmentation (family U)
      WithTerminal.starTerminal
      ((siteCechPresheaf (J := J) (D := AddCommGrpCat.{w})).obj F)) 0 := by
  refine (TauCeti.CategoryTheory.quasiIsoAt_cechAugmentation_zero_iff (family U)
    WithTerminal.starTerminal _).2 ?_
  intro E
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  let x' : Presheaf.FamilyOfElementsOnObjects (F.obj ⋙ coyoneda.obj E) U :=
    fun i => x i
  have hxC : Presheaf.FamilyOfElementsOnObjects.IsCompatible x' := by
    intro Z i j f g
    exact hx i j (WithTerminal.incl.obj Z) (WithTerminal.incl.map f)
      (WithTerminal.incl.map g) (WithTerminal.starTerminal.hom_ext _ _)
  have hFPres : Presieve.IsSheaf J (F.obj ⋙ coyoneda.obj E) := by
    have h := F.property E.unop
    rwa [Opposite.op_unop] at h
  have hF : Presheaf.IsSheaf J (F.obj ⋙ coyoneda.obj E) :=
    (isSheaf_iff_isSheaf_of_type _ _).2 hFPres
  obtain ⟨s, hs, -⟩ := hxC.existsUnique_section hU hF
  let cF : Cone F.obj :=
    { pt := E.unop
      π :=
        { app := fun X => s.val X
          naturality := by
            intro X Y f
            simp only [Functor.const_obj_map]
            exact (Functor.sections_property s f).symm } }
  let tΓ : E.unop ⟶ (Sheaf.Γ J AddCommGrpCat.{w}).obj F :=
    (Sheaf.isLimitConeΓ F).lift cF
  have htΓfac (X : Cᵒᵖ) : tΓ ≫ F.coneΓ.π.app X = s.val X :=
    (Sheaf.isLimitConeΓ F).fac cF X
  refine ⟨tΓ, fun i => ?_, fun t' ht' => ?_⟩
  · have h1 : tΓ ≫ F.coneΓ.π.app (op (U i)) = x i :=
      (htΓfac (op (U i))).trans (hs i)
    exact h1
  · let t'Γ : E.unop ⟶ (Sheaf.Γ J AddCommGrpCat.{w}).obj F := t'
    have ht'Γ (i : ι) : t'Γ ≫ F.coneΓ.π.app (op (U i)) = x i := ht' i
    have huniq : t'Γ = tΓ :=
      hU.ext F (Sheaf.isLimitConeΓ F) (fun i =>
        (ht'Γ i).trans ((htΓfac (op (U i))).trans (hs i)).symm)
    exact huniq

section SmallCech

variable {D : Type u} [Category.{v} D] [HasFiniteProducts D]

/-- Record the action of an arrow on sections, also after taking products with lists
of Čech intersections. The extra tests let us replace one coordinate at a time. -/
private theorem siteCechSmallHom (V : ι → D) (P : Dᵒᵖ ⥤ AddCommGrpCat.{w}) :
    ∃ (S : D → D → Type w) (q : ∀ X Y, (X ⟶ Y) → S X Y),
      (∀ X Y, Function.Surjective (q X Y)) ∧
      (∀ X Y (f g : X ⟶ Y), q X Y f = q X Y g → P.map f.op = P.map g.op) ∧
      (∀ X Y Z (k : X ⟶ Y) (f g : Y ⟶ Z), q Y Z f = q Y Z g →
        q X Z (k ≫ f) = q X Z (k ≫ g)) ∧
      (∀ X Y Z (f g : X ⟶ Y) (k : Y ⟶ Z), q X Y f = q X Y g →
        q X Z (f ≫ k) = q X Z (g ≫ k)) ∧
      ∀ X (n : ℕ) (a : Fin (n + 1) → ι) (f g : X ⟶ ∏ᶜ (V ∘ a)),
        (∀ i, q X _ (f ≫ Pi.π (V ∘ a) i) = q X _ (g ≫ Pi.π (V ∘ a) i)) →
          q X _ f = q X _ g := by
  let A := Σ n : ℕ, Fin (n + 1) → ι
  let T (s : List A) : D := s.foldr (fun a Z => (∏ᶜ (V ∘ a.2)) ⨯ Z) (⊤_ D)
  let test (X Y : D) (f : X ⟶ Y) (s : List A) :
      P.obj (op (Y ⨯ T s)) ⟶ P.obj (op (X ⨯ T s)) :=
    P.map (prod.map f (𝟙 (T s))).op
  let q (X Y : D) := Set.rangeFactorization (test X Y)
  have eq {X Y : D} (f g : X ⟶ Y) :
      q X Y f = q X Y g ↔ ∀ s, test X Y f s = test X Y g s :=
    ⟨fun e => congrFun (congrArg Subtype.val e), fun h => Subtype.ext (funext h)⟩
  have comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (s : List A) :
      test X Z (f ≫ g) s = test Y Z g s ≫ test X Y f s := by
    unfold test
    rw [← P.map_comp, ← op_comp, prod.map_map, Category.id_comp]
  refine ⟨_, q, fun _ _ => Set.rangeFactorization_surjective, ?_, ?_, ?_, ?_⟩
  · intro X Y f g h
    let i : X ⟶ X ⨯ T [] := prod.lift (𝟙 X) (terminal.from X)
    have fac (k : X ⟶ Y) : P.map k.op =
        P.map (prod.fst : Y ⨯ T [] ⟶ Y).op ≫ test X Y k [] ≫ P.map i.op := by
      unfold test
      rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp, Category.assoc,
        prod.map_fst, ← Category.assoc, show i ≫ prod.fst = 𝟙 X from prod.lift_fst _ _,
        Category.id_comp]
    rw [fac f, fac g, (eq f g).1 h []]
  · intro X Y Z k f g h
    exact (eq _ _).2 fun s => by rw [comp, comp, (eq f g).1 h s]
  · intro X Y Z f g k h
    exact (eq _ _).2 fun s => by rw [comp, comp, (eq f g).1 h s]
  intro X n a f g h
  let B := V ∘ a
  let Y := ∏ᶜ B
  -- Insert the new coordinate into a copy of the old tuple carried as an extra factor.
  have one (i : Fin (n + 1)) (b c : X ⟶ Y)
      (hi : q X _ (b ≫ Pi.π B i) = q X _ (c ≫ Pi.π B i))
      (ho : ∀ j, j ≠ i → b ≫ Pi.π B j = c ≫ Pi.π B j) : q X Y b = q X Y c := by
    apply (eq b c).2
    intro s
    let Z := T s
    let l : X ⨯ Z ⟶ X ⨯ (Y ⨯ Z) :=
      prod.lift prod.fst (prod.map b (𝟙 Z))
    let p (j : Fin (n + 1)) : B i ⨯ (Y ⨯ Z) ⟶ B j :=
      if e : j = i then by subst j; exact prod.fst
      else prod.snd ≫ prod.fst ≫ Pi.π B j
    let r : B i ⨯ (Y ⨯ Z) ⟶ Y ⨯ Z := prod.lift (Pi.lift p) (prod.snd ≫ prod.snd)
    have fac (d : X ⟶ Y) (hd : ∀ j, j ≠ i → b ≫ Pi.π B j = d ≫ Pi.π B j) :
        test X Y d s = P.map r.op ≫ test X _ (d ≫ Pi.π B i) (⟨n, a⟩ :: s) ≫
          P.map l.op := by
      have e : (l ≫ prod.map (d ≫ Pi.π B i) (𝟙 (Y ⨯ Z))) ≫ r = prod.map d (𝟙 Z) := by
        apply prod.hom_ext
        · apply Pi.hom_ext
          intro j
          simp only [r, Category.assoc, prod.lift_fst_assoc, Pi.lift_comp_π, prod.map_fst_assoc]
          by_cases hj : j = i
          · subst j
            simp [p, l]
          · simp [p, hj, l, hd j hj]
        · simp [r, l]
      change P.map (prod.map d (𝟙 Z)).op =
        P.map r.op ≫ P.map (prod.map (d ≫ Pi.π B i) (𝟙 (Y ⨯ Z))).op ≫ P.map l.op
      rw [← e, op_comp, op_comp, P.map_comp, P.map_comp]
    rw [fac b (fun _ _ => rfl), fac c ho, (eq _ _).1 hi (⟨n, a⟩ :: s)]
  let mix (s : Finset (Fin (n + 1))) : X ⟶ Y :=
    Pi.lift fun i => if i ∈ s then g ≫ Pi.π B i else f ≫ Pi.π B i
  have step (s : Finset (Fin (n + 1))) : q X Y f = q X Y (mix s) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : f = mix ∅ := Pi.hom_ext _ _ fun i => by simp [mix, B]
      exact congrArg (q X Y) e
    | @insert i s hi ih =>
      refine ih.trans (one i _ _ ?_ ?_)
      · simp [mix, hi]
        exact h i
      · intro j hj
        simp [mix, hj]
  have e : mix Finset.univ = g := Pi.hom_ext _ _ fun i => by simp [mix]
  exact (step Finset.univ).trans (congrArg (q X Y) e)

private theorem siteCechSmallYoneda (V : ι → D) (P : Dᵒᵖ ⥤ AddCommGrpCat.{w}) :
    ∃ (G : D ⥤ Dᵒᵖ ⥤ Type w) (q : ∀ X Y, (X ⟶ Y) → (G.obj Y).obj (op X)),
      (∀ X Y, Function.Surjective (q X Y)) ∧
      (∀ X Y (f g : X ⟶ Y), q X Y f = q X Y g → P.map f.op = P.map g.op) ∧
      (∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z),
        (G.obj Z).map f.op (q Y Z g) = q X Z (f ≫ g)) ∧
      (∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z),
        (G.map g).app (op X) (q X Y f) = q X Z (f ≫ g)) ∧
      ∀ (W : Dᵒᵖ) (n : ℕ) (a : Fin (n + 1) → ι),
        IsIso (piComparison (G ⋙ (evaluation Dᵒᵖ (Type w)).obj W) (V ∘ a)) := by
  obtain ⟨S, q, sur, act, pre, post, joint⟩ := siteCechSmallHom V P
  let rep (X Y : D) := Function.surjInv (sur X Y)
  let L {X Y : D} (f : X ⟶ Y) (Z : D) : S Y Z ⟶ S X Z :=
    TypeCat.ofHom fun x => q X Z (f ≫ rep Y Z x)
  let R (X : D) {Y Z : D} (g : Y ⟶ Z) : S X Y ⟶ S X Z :=
    TypeCat.ofHom fun x => q X Z (rep X Y x ≫ g)
  have hl {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) : L f Z (q Y Z g) = q X Z (f ≫ g) :=
    pre X Y Z f _ g (Function.surjInv_eq (sur Y Z) _)
  have hr {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) : R X g (q X Y f) = q X Z (f ≫ g) :=
    post X Y Z _ f g (Function.surjInv_eq (sur X Y) _)
  let F (Z : D) : Dᵒᵖ ⥤ Type w :=
    { obj W := S W.unop Z
      map f := L f.unop Z
      map_id := by
        intro W
        apply ConcreteCategory.hom_ext
        intro x
        obtain ⟨k, rfl⟩ := sur W.unop Z x
        rw [unop_id, hl, Category.id_comp]
        rfl
      map_comp := by
        intro W X Y f g
        apply ConcreteCategory.hom_ext
        intro x
        obtain ⟨k, rfl⟩ := sur W.unop Z x
        rw [unop_comp, types_comp_apply, hl, hl, hl, Category.assoc] }
  let m {Y Z : D} (g : Y ⟶ Z) : F Y ⟶ F Z :=
    { app W := R W.unop g
      naturality := by
        intro W X f
        apply ConcreteCategory.hom_ext
        intro x
        obtain ⟨k, rfl⟩ := sur W.unop Y x
        change R X.unop g (L f.unop Y (q _ _ k)) = L f.unop Z (R W.unop g (q _ _ k))
        rw [hl, hr, hr, hl, Category.assoc] }
  let G : D ⥤ Dᵒᵖ ⥤ Type w :=
    { obj := F
      map := m
      map_id := by
        intro Y
        apply NatTrans.ext
        funext W
        apply ConcreteCategory.hom_ext
        intro x
        obtain ⟨k, rfl⟩ := sur W.unop Y x
        change R W.unop (𝟙 Y) (q _ _ k) = q _ _ k
        rw [hr, Category.comp_id]
      map_comp := by
        intro X Y Z f g
        apply NatTrans.ext
        funext W
        apply ConcreteCategory.hom_ext
        intro x
        obtain ⟨k, rfl⟩ := sur W.unop X x
        change R W.unop (f ≫ g) (q _ _ k) = R W.unop g (R W.unop f (q _ _ k))
        rw [hr, hr, hr, Category.assoc] }
  refine ⟨G, q, sur, act, fun _ _ _ => hl, fun _ _ _ => hr, ?_⟩
  intro W n a
  let E := G ⋙ (evaluation Dᵒᵖ (Type w)).obj W
  let B := V ∘ a
  let H := fun j => E.obj (B j)
  have proj (k : W.unop ⟶ ∏ᶜ B) (j : Fin (n+1)) :
      Pi.π H j (piComparison E B (q _ _ k)) = q _ _ (k ≫ Pi.π B j) :=
    (piComparison_comp_π_apply E B j (q _ _ k)).trans (hr _ _)
  apply (CategoryTheory.isIso_iff_bijective (piComparison E B)).2
  constructor
  · intro x y h
    obtain ⟨f, rfl⟩ := sur W.unop (∏ᶜ B) x
    obtain ⟨g, rfl⟩ := sur W.unop (∏ᶜ B) y
    apply joint W.unop n a f g
    intro j
    exact (proj f j).symm.trans ((congrArg (fun z => Pi.π H j z) h).trans (proj g j))
  · intro y
    let k (j : Fin (n+1)) := rep W.unop (B j) (Pi.π H j y)
    refine ⟨q _ _ (Pi.lift (f := B) k), ?_⟩
    apply Types.limit_ext (Discrete.functor H)
    rintro ⟨j⟩
    refine (proj _ j).trans ?_
    rw [Pi.lift_comp_π]
    exact Function.surjInv_eq (sur W.unop (B j)) (Pi.π H j y)

omit [HasFiniteProducts D] in
private theorem siteCechSmallYonedaHomIso (P : Dᵒᵖ ⥤ AddCommGrpCat.{w})
    (G : D ⥤ Dᵒᵖ ⥤ Type w) (q : ∀ X Y, (X ⟶ Y) → (G.obj Y).obj (op X))
    (sur : ∀ X Y, Function.Surjective (q X Y))
    (act : ∀ X Y (f g : X ⟶ Y), q X Y f = q X Y g → P.map f.op = P.map g.op)
    (pre : ∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z),
      (G.obj Z).map f.op (q Y Z g) = q X Z (f ≫ g))
    (post : ∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z),
      (G.map g).app (op X) (q X Y f) = q X Z (f ≫ g)) :
    Nonempty ((G ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free.{w}).op ⋙
      preadditiveYoneda.obj P ≅ P ⋙ AddCommGrpCat.uliftFunctor.{u}) := by
  let ev (Y : D) : (G.obj Y ⋙ AddCommGrpCat.free ⟶ P) →+ ULift.{u} (P.obj (op Y)) :=
    { toFun := fun α => ULift.up (α.app (op Y) (AddCommGrpCat.freeMk (q Y Y (𝟙 Y))))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have ev_map {X Y : D} (α : G.obj Y ⋙ AddCommGrpCat.free ⟶ P) (f : X ⟶ Y) :
      α.app (op X) (AddCommGrpCat.freeMk (q X Y f)) = P.map f.op (ev Y α).down := by
    have e := α.naturality_apply f.op (AddCommGrpCat.freeMk (q Y Y (𝟙 Y)))
    rw [Functor.comp_map, AddCommGrpCat.free_map_apply, pre, Category.comp_id] at e
    exact e
  have bij (Y : D) : Function.Bijective (ev Y) := by
    constructor
    · intro α β h
      apply AddCommGrpCat.free_natTrans_ext
      intro X x
      obtain ⟨f, rfl⟩ := sur X.unop Y x
      rw [ev_map, ev_map, h]
    · rintro ⟨y⟩
      let b (X : Dᵒᵖ) (x : (G.obj Y).obj X) : P.obj X :=
        P.map (Function.surjInv (sur X.unop Y) x).op y
      have hb (X : D) (f : X ⟶ Y) : b (op X) (q X Y f) = P.map f.op y := by
        exact congrArg (fun k : P.obj (op Y) ⟶ P.obj (op X) => k y)
          (act X Y _ f (Function.surjInv_eq (sur X Y) _))
      let α : G.obj Y ⋙ AddCommGrpCat.free ⟶ P :=
        { app X := AddCommGrpCat.freeDesc (b X)
          naturality := by
            intro X Z k
            apply AddCommGrpCat.freeDesc_naturality (F := G.obj Y) (H := P) b k
            intro x
            obtain ⟨f, rfl⟩ := sur X.unop Y x
            change b (op Z.unop) ((G.obj Y).map k.unop.op (q X.unop Y f)) =
              P.map k.unop.op (b (op X.unop) (q X.unop Y f))
            rw [pre, hb, hb, op_comp, Functor.map_comp_apply] }
      refine ⟨α, congrArg ULift.up ?_⟩
      change AddCommGrpCat.freeDesc (b (op Y)) (AddCommGrpCat.freeMk (q Y Y (𝟙 Y))) = y
      rw [AddCommGrpCat.freeDesc_apply, hb, op_id, Functor.map_id_apply]
  refine ⟨NatIso.ofComponents (fun X =>
    (AddEquiv.ofBijective (ev X.unop) (bij X.unop)).toAddCommGrpIso) ?_⟩
  intro X Y k
  apply ConcreteCategory.hom_ext
  intro α
  change ULift.up (α.app Y (AddCommGrpCat.free.map ((G.map k.unop).app (op Y.unop))
    (AddCommGrpCat.freeMk (q Y.unop Y.unop (𝟙 Y.unop))))) =
      ULift.up (P.map k (ev X.unop α).down)
  rw [AddCommGrpCat.free_map_apply, post, Category.id_comp]
  exact congrArg ULift.up (ev_map α k.unop)

open TauCeti.CategoryTheory in
private theorem siteCechPositiveExact (V : ι → D) (P : Dᵒᵖ ⥤ AddCommGrpCat.{w})
    [Injective P] (n : ℕ) : ((cechComplexFunctor V).obj P).ExactAt (n + 1) := by
  obtain ⟨G, q, sur, act, pre, post, prod⟩ := siteCechSmallYoneda V P
  obtain ⟨e⟩ := siteCechSmallYonedaHomIso P G q sur act pre post
  let R := (G ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free.{w}).op
  -- Evaluate the free complex objectwise, where it is the free complex on a family of types.
  have free : ((cechComplexFunctor V).obj R).ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff, ← ShortComplex.exact_unop_iff,
      ShortComplex.exact_iff_evaluation]
    intro W
    let E := (evaluation Dᵒᵖ AddCommGrpCat.{w}).obj W
    change (((E.op.mapHomologicalComplex _).obj ((cechComplexFunctor V).obj R)).sc
      (n + 1)).unop.Exact
    rw [ShortComplex.exact_unop_iff]
    have (m : ℕ) : PreservesLimitsOfShape (Discrete (Fin (m + 1) → ι)) E.op :=
      preservesLimitsOfShape_op _ _
    refine (exactAt_iff_of_quasiIsoAt ((cechComplexFunctorMapIso V E.op).app R).hom _).2 ?_
    let H := G ⋙ (evaluation Dᵒᵖ (Type w)).obj W
    change ((cechComplexFunctor V).obj (H.op ⋙ AddCommGrpCat.free.{w}.op)).ExactAt (n + 1)
    exact (Functor.exactAt_cechComplexFunctor_obj_comp_iff H V AddCommGrpCat.free.op
      (prod W) _).2 (exactAt_cechComplexFunctor_obj_free_op _ n)
  -- Apply Hom(-,P) before lifting any coefficients, then reflect exactness.
  have := (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj P).1 inferInstance
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (preadditiveYoneda.obj P)
  have : PreservesLimitsOfSize.{w, w} (preadditiveYoneda.obj P) := preservesLimitsOfSize_shrink _
  have h₀ := free.map (preadditiveYoneda.obj P)
  have h₁ := (exactAt_iff_of_quasiIsoAt ((cechComplexFunctorMapIso V
    (preadditiveYoneda.obj P)).app R).hom (n + 1)).1 h₀
  have h₂ := (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor V).mapIso e).hom (n + 1)).1 h₁
  have h₃ := (exactAt_iff_of_quasiIsoAt ((cechComplexFunctorMapIso V
    AddCommGrpCat.uliftFunctor.{u}).app P).hom (n + 1)).2 h₂
  exact (ShortComplex.exact_map_iff_of_faithful _ AddCommGrpCat.uliftFunctor.{u}).1 h₃

/-- Public wrapper: the Čech complex of an injective presheaf for a family is exact in
every positive degree. -/
theorem siteCechPositiveExact_public (V : ι → D) (P : Dᵒᵖ ⥤ AddCommGrpCat.{w})
    [Injective P] (n : ℕ) : ((cechComplexFunctor V).obj P).ExactAt (n + 1) :=
  siteCechPositiveExact V P n

end SmallCech

private theorem siteCechTotalGlobalSectionsAugmentationQuasiIso
    (U : ι → C) (hU : J.CoversTop U)
    (F : Sheaf J AddCommGrpCat.{w}) (I : InjectiveResolution F) :
    let extension := siteCechPresheaf (J := J) (D := AddCommGrpCat.{w})
    let D := extension ⋙ cechComplexFunctor (family U)
    let B := HomologicalComplex₂.flip
      ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
    let S := ((Sheaf.Γ J AddCommGrpCat.{w}).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    let Tot := B.total (ComplexShape.up ℕ)
    ∀ (a : S ⟶ Tot),
      (∀ q : ℕ, a.f q =
        (Limits.Pi.lift fun t : Fin 1 → ι =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ (family U ∘ t))).op) ≫
          B.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) →
      QuasiIso a := by
  apply siteCechTotalAugmentationQuasiIsoOfRows U I.cocomplex
  intro q
  let P := (siteCechPresheaf (J := J) (D := AddCommGrpCat.{w})).obj (I.cocomplex.X q)
  have hzero : QuasiIsoAt (TauCeti.CategoryTheory.cechAugmentation (family U)
      WithTerminal.starTerminal P) 0 :=
    siteCechPresheaf_cechAugmentation_quasiIsoAt_zero U hU (I.cocomplex.X q)
  have hpositive : ∀ n : ℕ, ((cechComplexFunctor (family U)).obj P).ExactAt (n + 1) := by
    let : Injective (I.cocomplex.X q) := I.injective q
    let : Injective P := siteCechPresheaf_injective_obj (I.cocomplex.X q)
    exact siteCechPositiveExact (family U) P
  apply (TauCeti.CategoryTheory.quasiIso_cechAugmentation_iff (family U)
    WithTerminal.starTerminal P).2
  exact ⟨(TauCeti.CategoryTheory.quasiIsoAt_cechAugmentation_zero_iff (family U)
    WithTerminal.starTerminal P).1 hzero, hpositive⟩

/-- The maps into the total complex from global sections and from the Čech complex of the
resolved sheaf have the component formulas of the two augmentations. For a cover, the
global-sections augmentation induces an isomorphism in cohomology. -/
@[blueprint "site_cech_total_augmentations"]
theorem siteCechTotalAugmentations
    (U : ι → C) (hU : J.CoversTop U)
    (F : Sheaf J AddCommGrpCat.{w}) (I : InjectiveResolution F) :
    let extension := siteCechPresheaf (J := J) (D := AddCommGrpCat.{w})
    let D := extension ⋙ cechComplexFunctor (family U)
    let B := HomologicalComplex₂.flip
      ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
    let S := ((Sheaf.Γ J AddCommGrpCat.{w}).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    let Tot := B.total (ComplexShape.up ℕ)
    ∃ (a : S ⟶ Tot) (b : D.obj F ⟶ Tot),
      (∀ q : ℕ, a.f q =
        (Limits.Pi.lift fun t : Fin 1 → ι =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ (family U ∘ t))).op) ≫
          B.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) ∧
      (∀ p : ℕ, b.f p =
        (D.map (I.ι.f 0)).f p ≫
          B.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) ∧
      QuasiIso a := by
  let extension := siteCechPresheaf (J := J) (D := AddCommGrpCat.{w})
  let D := extension ⋙ cechComplexFunctor (family U)
  let B := HomologicalComplex₂.flip
    ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
  let S := ((Sheaf.Γ J AddCommGrpCat.{w}).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let Tot := B.total (ComplexShape.up ℕ)
  obtain ⟨a, b, ha, hb⟩ := siteCechTotalAugmentationMaps U F I
  have hqa : QuasiIso a := siteCechTotalGlobalSectionsAugmentationQuasiIso U hU F I a ha
  exact ⟨a, b, ha, ⟨hb, hqa⟩⟩

end HodgeAtoms
