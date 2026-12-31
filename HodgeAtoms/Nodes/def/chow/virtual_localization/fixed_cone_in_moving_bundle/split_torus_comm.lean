module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.pointed_torsor_translation
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.pointed_torsor_translation.api

/-!
# Commutativity of split tori and section-independence of torsor translations

1. `splitTorusOver_mul_comm`: for any `U : Over S`, the group of `U`-points of
   `splitTorusOver S I` is commutative.
2. For any commutative group scheme `G : Grp (Over S)` (i.e. `∀ U g h, g * h = h * g` on
   `yonedaGrp.obj G`), the torsor translation `pointedTorsorTranslation G q s hs g` is:
   - unital (`g = 1 ↦ 𝟙 q`) and multiplicative (`g₁ * g₂ ↦ τ_{g₂} ≫ τ_{g₁}`),
   - independent of the choice of section `s`,
   - natural with respect to every `QuotientStackHom q₁ q₂` over `U`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

private lemma yonedaGrp_one_left {S : Scheme.{u}} (G : Grp (Over S)) (W : Over S) :
    ((1 : (yonedaGrp.obj G).obj (op W)) : W ⟶ G.X).left = W.hom ≫ (η[G.X]).left := by
  show ((toUnit W ≫ η[G.X]) : W ⟶ G.X).left = W.hom ≫ (η[G.X]).left
  rw [Over.comp_left, Over.toUnit_left]

private lemma yonedaGrp_mul {S : Scheme.{u}} (G : Grp (Over S)) (W : Over S)
    (k₁ k₂ : (yonedaGrp.obj G).obj (op W)) :
    ((k₁ * k₂ : (yonedaGrp.obj G).obj (op W)) : W ⟶ G.X) =
      lift (k₁ : W ⟶ G.X) (k₂ : W ⟶ G.X) ≫ μ[G.X] := by
  show lift (k₁ : W ⟶ G.X) (k₂ : W ⟶ G.X) ≫ μ[G.X] =
    lift (k₁ : W ⟶ G.X) (k₂ : W ⟶ G.X) ≫ μ[G.X]
  rfl

private lemma overHom_one_left {S : Scheme.{u}} (Y W : Over S) [MonObj Y] :
    (1 : W ⟶ Y).left = W.hom ≫ (η[Y]).left := by
  rw [Hom.one_def, Over.comp_left, Over.toUnit_left]

open scoped Obj in
private lemma eta_pullback_fst {Z : Scheme.{u}} {Y : Over Z} [MonObj Y] {X : Scheme.{u}}
    (f : X ⟶ Z) :
    (η[(Over.pullback f).obj Y]).left ≫ pullback.fst Y.hom f = f ≫ (η[Y]).left := by
  rw [Functor.obj.η_def, Over.comp_left]
  simp only [Over.pullback_map_left, Over.ε_pullback_left, pullback.lift_fst, Category.assoc]
  rw [← Category.assoc]
  congr 1
  show inv (pullback.snd (𝟙 Z) f) ≫ pullback.fst (𝟙 Z) f = f
  rw [← Category.comp_id (pullback.fst (𝟙 Z) f), pullback.condition, ← Category.assoc,
    IsIso.inv_hom_id, Category.id_comp]

open scoped Obj in
private lemma mu_pullback_fst {Z : Scheme.{u}} {Y : Over Z} [MonObj Y] {X : Scheme.{u}}
    (f : X ⟶ Z) {W : Over X} (k₁ k₂ : W ⟶ (Over.pullback f).obj Y) :
    pullback.lift k₁.left k₂.left (by rw [Over.w k₁, Over.w k₂]) ≫
        (μ[(Over.pullback f).obj Y]).left ≫ pullback.fst Y.hom f =
      pullback.lift (k₁.left ≫ pullback.fst Y.hom f) (k₂.left ≫ pullback.fst Y.hom f)
        (by
          rw [Category.assoc, Category.assoc, pullback.condition,
            ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ f) ((Over.w k₁).trans (Over.w k₂).symm)) ≫ (μ[Y]).left := by
  rw [Functor.obj.μ_def, Over.comp_left]
  simp only [Over.pullback_map_left, pullback.lift_fst, Category.assoc]
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (μ[Y]).left) ?_
  apply pullback.hom_ext
  · erw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_fst]
    simp only [← Category.assoc, pullback.lift_fst]
  · erw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_snd]
    simp only [← Category.assoc, pullback.lift_snd]

private lemma isoSpec_inv_comp_eq_over_hom {A : Scheme.{u}} [IsAffine A] {S : Scheme.{u}}
    (φ : A ⟶ S) (f : S ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)))
    [Algebra (ULift.{u} ℤ) Γ(A, ⊤)]
    (hAlg : algebraMap (ULift.{u} ℤ) Γ(A, ⊤) =
      ((φ ≫ f).appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℤ))).inv.hom)) :
    (A.isoSpec.inv ≫ φ ≫ f : Spec Γ(A, ⊤) ⟶ Spec (CommRingCat.of (ULift.{u} ℤ))) =
      ((Spec Γ(A, ⊤)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ)))).hom := by
  rw [← Scheme.isoSpec_inv_naturality (φ ≫ f)]
  simp [Scheme.Spec.map_comp]
  rw [AlgebraicGeometry.specOverSpec_over]
  erw [← Scheme.Spec.map_comp, hAlg]
  congr 1

private lemma pullbackPointHom_witness {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)))
    (G : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))) {W : Over S}
    (e : Spec Γ(W.left, ⊤) ≅ W.left) [Algebra (ULift.{u} ℤ) Γ(W.left, ⊤)]
    (he : (e.hom ≫ W.hom ≫ f : Spec Γ(W.left, ⊤) ⟶ Spec (CommRingCat.of (ULift.{u} ℤ))) =
      ((Spec Γ(W.left, ⊤)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ)))).hom)
    (k : W ⟶ ((Over.pullback f).mapGrp.obj G).X) :
    (e.hom ≫ k.left ≫ pullback.fst G.X.hom f) ≫ G.X.hom =
      ((Spec Γ(W.left, ⊤)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ)))).hom := by
  have step1 : (e.hom ≫ k.left ≫ pullback.fst G.X.hom f) ≫ G.X.hom =
      e.hom ≫ (k.left ≫ pullback.snd G.X.hom f) ≫ f := by
    erw [← Category.assoc e.hom k.left (pullback.fst G.X.hom f),
      Category.assoc (e.hom ≫ k.left) (pullback.fst G.X.hom f) G.X.hom,
      Category.assoc e.hom k.left (pullback.fst G.X.hom f ≫ G.X.hom),
      pullback.condition,
      ← Category.assoc k.left (pullback.snd G.X.hom f) f]
  have step2 : e.hom ≫ (k.left ≫ pullback.snd G.X.hom f) ≫ f = e.hom ≫ W.hom ≫ f := by
    have hkw : k.left ≫ pullback.snd G.X.hom f = W.hom := Over.w k
    erw [hkw]
  exact step1.trans (step2.trans he)

open scoped Obj in
private noncomputable def pullbackPointHom {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)))
    (G : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))) {W : Over S}
    (e : Spec Γ(W.left, ⊤) ≅ W.left) [Algebra (ULift.{u} ℤ) Γ(W.left, ⊤)]
    (he : (e.hom ≫ W.hom ≫ f : Spec Γ(W.left, ⊤) ⟶ Spec (CommRingCat.of (ULift.{u} ℤ))) =
      ((Spec Γ(W.left, ⊤)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ)))).hom) :
    (yonedaGrp.obj ((Over.pullback f).mapGrp.obj G)).obj (op W) →*
      (((Spec Γ(W.left, ⊤)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ)))) ⟶ G.X) where
  toFun k := Over.homMk (e.hom ≫ k.left ≫ pullback.fst G.X.hom f)
    (pullbackPointHom_witness f G e he k)
  map_one' := by
    apply Over.OverMorphism.ext
    show e.hom ≫ ((1 : (yonedaGrp.obj ((Over.pullback f).mapGrp.obj G)).obj (op W)) :
        W ⟶ ((Over.pullback f).mapGrp.obj G).X).left ≫ pullback.fst G.X.hom f =
      (1 : ((Spec Γ(W.left, ⊤)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ))) ⟶ G.X)).left
    rw [yonedaGrp_one_left, overHom_one_left]
    have c1 : e.hom ≫ (W.hom ≫ (η[((Over.pullback f).mapGrp.obj G).X]).left) ≫
        pullback.fst G.X.hom f =
        e.hom ≫ W.hom ≫ ((η[((Over.pullback f).mapGrp.obj G).X]).left ≫
          pullback.fst G.X.hom f) := by
      erw [Category.assoc]
    have c2 : e.hom ≫ W.hom ≫ ((η[((Over.pullback f).mapGrp.obj G).X]).left ≫
          pullback.fst G.X.hom f) =
        e.hom ≫ W.hom ≫ (f ≫ (η[G.X]).left) := by
      erw [eta_pullback_fst f]
    have c3 : e.hom ≫ W.hom ≫ (f ≫ (η[G.X]).left) =
        (e.hom ≫ W.hom ≫ f) ≫ (η[G.X]).left := by
      simp only [Category.assoc]
    exact c1.trans (c2.trans (c3.trans (congrArg (· ≫ (η[G.X]).left) he)))
  map_mul' := fun k₁ k₂ => by
    apply Over.OverMorphism.ext
    erw [show ((Over.homMk (e.hom ≫ ((k₁ * k₂ :
            (yonedaGrp.obj ((Over.pullback f).mapGrp.obj G)).obj (op W)) :
            W ⟶ ((Over.pullback f).mapGrp.obj G).X).left ≫ pullback.fst G.X.hom f)
          (pullbackPointHom_witness f G e he (k₁ * k₂)) :
          ((Spec Γ(W.left, ⊤)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ)))) ⟶ G.X)).left =
          e.hom ≫ ((k₁ * k₂ :
            (yonedaGrp.obj ((Over.pullback f).mapGrp.obj G)).obj (op W)) :
            W ⟶ ((Over.pullback f).mapGrp.obj G).X).left ≫
            pullback.fst G.X.hom f from rfl]
    rw [yonedaGrp_mul]
    conv_rhs => rw [Hom.mul_def, Over.comp_left, Over.lift_left]
    simp only [show ((Over.homMk (e.hom ≫ k₁.left ≫ pullback.fst G.X.hom f)
          (pullbackPointHom_witness f G e he k₁) :
          ((Spec Γ(W.left, ⊤)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ)))) ⟶ G.X)).left =
          e.hom ≫ k₁.left ≫ pullback.fst G.X.hom f from rfl,
      show ((Over.homMk (e.hom ≫ k₂.left ≫ pullback.fst G.X.hom f)
          (pullbackPointHom_witness f G e he k₂) :
          ((Spec Γ(W.left, ⊤)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ)))) ⟶ G.X)).left =
          e.hom ≫ k₂.left ≫ pullback.fst G.X.hom f from rfl]
    erw [Over.comp_left, Over.lift_left, Category.assoc, mu_pullback_fst f k₁ k₂,
      ← Category.assoc]
    refine congrArg (· ≫ (μ[G.X]).left) ?_
    apply pullback.hom_ext
    · erw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
      rfl
    · erw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
      rfl

/-- For any `U : Over S`, the group of `U`-points of `splitTorusOver S I` is commutative. -/
theorem splitTorusOver_mul_comm (S : Scheme.{u}) (I : Type u) [Finite I]
    (U : Over S) (g h : (yonedaGrp.obj (splitTorusOver S I)).obj (op U)) :
    g * h = h * g := by
  let T₀ := TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) I
  let pS : S ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) := specULiftZIsTerminal.from S
  let F : Over (Spec (CommRingCat.of (ULift.{u} ℤ))) ⥤ Over S := Over.pullback pS
  -- Projection from the pullback `splitTorusOver S I` to `T₀`.
  let proj : (splitTorusOver S I).X.left ⟶ T₀.X.left := pullback.fst T₀.X.hom pS
  apply Over.OverMorphism.ext
  apply U.left.affineCover.hom_ext
  intro i
  let A := U.left.affineCover.X i
  let f : A ⟶ U.left := U.left.affineCover.f i
  -- It suffices to check equality after postcomposing with `pullback.fst` and `pullback.snd`.
  apply pullback.hom_ext
  · -- First component: maps `Spec A ⟶ T₀.X.left` over `Spec (ULift ℤ)`.
    let U_A : Over S := Over.mk (f ≫ U.hom)
    let fOver : U_A ⟶ U := Over.homMk f rfl
    let gA : (yonedaGrp.obj (splitTorusOver S I)).obj (op U_A) :=
      (yonedaGrp.obj (splitTorusOver S I)).map fOver.op g
    let hA : (yonedaGrp.obj (splitTorusOver S I)).obj (op U_A) :=
      (yonedaGrp.obj (splitTorusOver S I)).map fOver.op h
    have hmulL : (f ≫ (g * h).left) ≫ proj = (gA * hA).left ≫ proj := by
      have hmap := ((yonedaGrp.obj (splitTorusOver S I)).map fOver.op).hom.map_mul g h
      exact congrArg (fun k : U_A ⟶ (splitTorusOver S I).X => k.left ≫ proj) hmap
    have hmulR : (f ≫ (h * g).left) ≫ proj = (hA * gA).left ≫ proj := by
      have hmap := ((yonedaGrp.obj (splitTorusOver S I)).map fOver.op).hom.map_mul h g
      exact congrArg (fun k : U_A ⟶ (splitTorusOver S I).X => k.left ≫ proj) hmap
    show (f ≫ (g * h).left) ≫ proj = (f ≫ (h * g).left) ≫ proj
    rw [hmulL, hmulR]
    -- Transport to `Spec (Γ(A, ⊤))` over `Spec (ULift ℤ)` where `schemePointsMulEquiv` applies.
    let R_A := Γ(A, ⊤)
    letI : Algebra (ULift.{u} ℤ) R_A :=
      ((U_A.hom ≫ pS).appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℤ))).inv.hom) |>.toAlgebra
    let eSpec : Spec R_A ≅ A := A.isoSpec.symm
    haveI : IsAffine U_A.left := inferInstanceAs (IsAffine A)
    letI : Algebra (ULift.{u} ℤ) Γ(U_A.left, ⊤) :=
      inferInstanceAs (Algebra (ULift.{u} ℤ) R_A)
    have heq : (eSpec.hom ≫ U_A.hom ≫ pS :
        Spec R_A ⟶ Spec (CommRingCat.of (ULift.{u} ℤ))) =
        ((Spec R_A).asOver (Spec (CommRingCat.of (ULift.{u} ℤ)))).hom :=
      isoSpec_inv_comp_eq_over_hom (A := A) U_A.hom pS rfl
    let toT₀ := pullbackPointHom (W := U_A) pS
      (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) I) eSpec heq
    have hcomm : toT₀ (gA * hA) = toT₀ (hA * gA) := by
      erw [map_mul, map_mul]
      apply (TauCeti.SplitTorus.schemePointsMulEquiv (R := ULift.{u} ℤ) (A := R_A)
        (sigma := I)).injective
      erw [map_mul, map_mul, mul_comm]
    have hleft := congrArg CommaMorphism.left hcomm
    exact (cancel_epi eSpec.hom).mp hleft
  · -- Second component: both agree with `f ≫ U.hom` because both are morphisms over `S`.
    change f ≫ (g * h).left ≫ (splitTorusOver S I).X.hom =
      f ≫ (h * g).left ≫ (splitTorusOver S I).X.hom
    rw [Over.w (g * h), Over.w (h * g)]

/-- Evaluating `pointedTorsorHomOfSections` at `s₁` yields `s₂`. -/
theorem pointedTorsorHomOfSections_section {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q₁ q₂ : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s₁ : U ⟶ q₁.E) (hs₁ : s₁ ≫ q₁.π = 𝟙 U)
    (s₂ : U ⟶ q₂.E) (hs₂ : s₂ ≫ q₂.π = 𝟙 U) :
    s₁ ≫ (pointedTorsorHomOfSections G q₁ q₂ s₁ hs₁ s₂ hs₂).u = s₂ := by
  letI := q₁.act
  letI := q₂.act
  have h1 : lift (toUnit U ≫ η[G.X]) (𝟙 U) ≫
      (pointedTorsorTrivialization G q₁ s₁ hs₁).hom = s₁ := by
    rw [pointedTorsorTrivialization_comp_lift, sectionTranslate_eq]
    have hs₁' : lift (toUnit U ≫ η[G.X]) s₁ =
        (λ_ U).inv ≫ (η[G.X] ▷ U) ≫ (G.X ◁ s₁) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hs₁']
    simp only [Category.assoc, ← MonoidalCategory.whisker_exchange_assoc, ModObj.one_smul_self, ← MonoidalCategory.leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  have h2 : lift (toUnit U ≫ η[G.X]) (𝟙 U) ≫
      (pointedTorsorTrivialization G q₂ s₂ hs₂).hom = s₂ := by
    rw [pointedTorsorTrivialization_comp_lift, sectionTranslate_eq]
    have hs₂' : lift (toUnit U ≫ η[G.X]) s₂ =
        (λ_ U).inv ≫ (η[G.X] ▷ U) ≫ (G.X ◁ s₂) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hs₂']
    simp only [Category.assoc, ← MonoidalCategory.whisker_exchange_assoc, ModObj.one_smul_self, ← MonoidalCategory.leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  have hlift : lift (toUnit U ≫ η[G.X]) (𝟙 U) =
      s₁ ≫ (pointedTorsorTrivialization G q₁ s₁ hs₁).inv := by
    nth_rw 1 [← h1]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [pointedTorsorHomOfSections_u, ← Category.assoc, ← hlift, h2]

/-- Evaluating `pointedTorsorTranslation G q s hs g` at `s` yields `sectionTranslate G q g s`. -/
theorem pointedTorsorTranslation_section {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X) :
    s ≫ (pointedTorsorTranslation G q s hs g).u = sectionTranslate G q g s := by
  rw [pointedTorsorTranslation_eq]
  exact pointedTorsorHomOfSections_section G q q s hs _ _

/-- Action of `1` on a section is the identity. -/
theorem sectionTranslate_one {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) :
    sectionTranslate G q (1 : (yonedaGrp.obj G).obj (op U)) s = s := by
  letI := q.act
  show sectionTranslate G q (toUnit U ≫ η[G.X]) s = s
  rw [sectionTranslate_eq]
  have h1 : lift (toUnit U ≫ η[G.X]) s =
      (λ_ U).inv ≫ (η[G.X] ▷ U) ≫ (G.X ◁ s) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h1]
  simp only [Category.assoc, ← MonoidalCategory.whisker_exchange_assoc, ModObj.one_smul_self, ← MonoidalCategory.leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- Action of `lift g h ≫ μ[G.X]` on a section is `g • (h • s)`. -/
theorem sectionTranslate_mul {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (g h : U ⟶ G.X) (s : U ⟶ q.E) :
    sectionTranslate G q (lift g h ≫ μ[G.X]) s =
      sectionTranslate G q g (sectionTranslate G q h s) := by
  letI := q.act
  rw [sectionTranslate_eq, sectionTranslate_eq, sectionTranslate_eq]
  have hmul : lift (lift g h ≫ μ[G.X]) s =
      lift (lift g h) s ≫ (μ[G.X] ▷ q.E) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst, lift_fst_assoc]
    · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
  have hassoc : (lift (lift g h) s ≫ (α_ G.X G.X q.E).hom) ≫ (G.X ◁ γ[G.X, q.E]) =
      lift g (lift h s ≫ γ[G.X, q.E]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  rw [hmul, Category.assoc, ModObj.mul_smul_self]
  simp only [← Category.assoc, hassoc]

/-- `G`-equivariance of `α : QuotientStackHom q₁ q₂` on translated sections. -/
theorem sectionTranslate_comp_hom {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} {q₁ q₂ : QuotientStackObj G.X (Over.mk (𝟙 S)) U}
    (g : U ⟶ G.X) (s : U ⟶ q₁.E) (α : QuotientStackHom q₁ q₂) :
    sectionTranslate G q₁ g s ≫ α.u = sectionTranslate G q₂ g (s ≫ α.u) := by
  letI := q₁.act
  letI := q₂.act
  rw [sectionTranslate_eq, sectionTranslate_eq]
  rw [Category.assoc, α.equivariant.smul_hom, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [MonoidalCategory.selfLeftAction_actionHomLeft]

/-- For a commutative group scheme `G`, `pointedTorsorTranslation` is independent of `s`. -/
theorem pointedTorsorTranslation_indep_section {S : Scheme.{u}} (G : Grp (Over S))
    (hComm : ∀ (U : Over S) (g h : (yonedaGrp.obj G).obj (op U)), g * h = h * g)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s₁ s₂ : U ⟶ q.E) (hs₁ : s₁ ≫ q.π = 𝟙 U) (hs₂ : s₂ ≫ q.π = 𝟙 U)
    (g : (yonedaGrp.obj G).obj (op U)) :
    pointedTorsorTranslation G q s₁ hs₁ g = pointedTorsorTranslation G q s₂ hs₂ g := by
  obtain ⟨h, hh, _⟩ := pointedTorsorHom_existsUnique_groupPoint G s₁ hs₁ s₂ hs₂ (𝟙 q)
  have hs1 : s₁ = sectionTranslate G q h s₂ := by
    rw [show QuotientStackHom.u (𝟙 q) = 𝟙 q.E from rfl, Category.comp_id] at hh
    exact hh
  apply pointedTorsorHom_ext_of_section G s₁ hs₁
  have key : ∀ g' : U ⟶ G.X,
      s₁ ≫ (pointedTorsorTranslation G q s₁ hs₁ g').u =
        s₁ ≫ (pointedTorsorTranslation G q s₂ hs₂ g').u := by
    intro g'
    have hmulcomm : lift g' h ≫ μ[G.X] = lift h g' ≫ μ[G.X] := by
      rw [← Hom.mul_def, ← Hom.mul_def]
      exact hComm U g' h
    rw [pointedTorsorTranslation_section, hs1, sectionTranslate_comp_hom,
      pointedTorsorTranslation_section, ← sectionTranslate_mul,
      ← sectionTranslate_mul, hmulcomm]
  exact key g

/-- For a commutative group scheme `G`, `pointedTorsorTranslation` commutes with every
`QuotientStackHom q₁ q₂`. -/
theorem pointedTorsorTranslation_comm_hom {S : Scheme.{u}} (G : Grp (Over S))
    (hComm : ∀ (U : Over S) (g h : (yonedaGrp.obj G).obj (op U)), g * h = h * g)
    {U : Over S} {q₁ q₂ : QuotientStackObj G.X (Over.mk (𝟙 S)) U}
    (s₁ : U ⟶ q₁.E) (hs₁ : s₁ ≫ q₁.π = 𝟙 U)
    (s₂ : U ⟶ q₂.E) (hs₂ : s₂ ≫ q₂.π = 𝟙 U)
    (g : (yonedaGrp.obj G).obj (op U)) (α : QuotientStackHom q₁ q₂) :
    @CategoryStruct.comp _ (quotientStackCategory G.X (Over.mk (𝟙 S)) U).toCategoryStruct
        _ _ _ (pointedTorsorTranslation G q₁ s₁ hs₁ g) α =
      @CategoryStruct.comp _ (quotientStackCategory G.X (Over.mk (𝟙 S)) U).toCategoryStruct
        _ _ _ α (pointedTorsorTranslation G q₂ s₂ hs₂ g) := by
  obtain ⟨h, hh, _⟩ := pointedTorsorHom_existsUnique_groupPoint G s₁ hs₁ s₂ hs₂ α
  apply pointedTorsorHom_ext_of_section G s₁ hs₁
  change (s₁ ≫ (pointedTorsorTranslation G q₁ s₁ hs₁ g).u) ≫ α.u =
    (s₁ ≫ α.u) ≫ (pointedTorsorTranslation G q₂ s₂ hs₂ g).u
  have key : ∀ g' : U ⟶ G.X,
      (s₁ ≫ (pointedTorsorTranslation G q₁ s₁ hs₁ g').u) ≫ α.u =
        (s₁ ≫ α.u) ≫ (pointedTorsorTranslation G q₂ s₂ hs₂ g').u := by
    intro g'
    have hmulcomm : lift g' h ≫ μ[G.X] = lift h g' ≫ μ[G.X] := by
      rw [← Hom.mul_def, ← Hom.mul_def]
      exact hComm U g' h
    rw [pointedTorsorTranslation_section, sectionTranslate_comp_hom, hh,
      sectionTranslate_comp_hom, pointedTorsorTranslation_section,
      ← sectionTranslate_mul, ← sectionTranslate_mul, hmulcomm]
  exact key g

/-- `pointedTorsorTranslation` sends `1` to `𝟙 q`. -/
theorem pointedTorsorTranslation_one {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) :
    pointedTorsorTranslation G q s hs (1 : (yonedaGrp.obj G).obj (op U)) = 𝟙 q := by
  apply pointedTorsorHom_ext_of_section G s hs
  have hsec := pointedTorsorTranslation_section G q s hs
    (1 : (yonedaGrp.obj G).obj (op U))
  rw [hsec, sectionTranslate_one, show QuotientStackHom.u (𝟙 q) = 𝟙 q.E from rfl,
    Category.comp_id]

/-- For commutative `G`, `pointedTorsorTranslation` is a group homomorphism `g ↦ τ_g`. -/
theorem pointedTorsorTranslation_mul {S : Scheme.{u}} (G : Grp (Over S))
    (hComm : ∀ (U : Over S) (g h : (yonedaGrp.obj G).obj (op U)), g * h = h * g)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U)
    (g h : (yonedaGrp.obj G).obj (op U)) :
    pointedTorsorTranslation G q s hs (g * h) =
      @CategoryStruct.comp _ (quotientStackCategory G.X (Over.mk (𝟙 S)) U).toCategoryStruct
        _ _ _ (pointedTorsorTranslation G q s hs g)
        (pointedTorsorTranslation G q s hs h) := by
  apply pointedTorsorHom_ext_of_section G s hs
  change s ≫ (pointedTorsorTranslation G q s hs (g * h)).u =
    (s ≫ (pointedTorsorTranslation G q s hs g).u) ≫ (pointedTorsorTranslation G q s hs h).u
  have key : ∀ g' h' : U ⟶ G.X,
      s ≫ (pointedTorsorTranslation G q s hs (lift g' h' ≫ μ[G.X])).u =
        (s ≫ (pointedTorsorTranslation G q s hs g').u) ≫
          (pointedTorsorTranslation G q s hs h').u := by
    intro g' h'
    rw [pointedTorsorTranslation_section, pointedTorsorTranslation_section,
      sectionTranslate_comp_hom, pointedTorsorTranslation_section,
      ← sectionTranslate_mul]
  exact key g h

end HodgeAtoms.Stack
