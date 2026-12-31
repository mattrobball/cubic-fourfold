module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_smul
import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

namespace Stack

/-- Descent of a `G`-invariant morphism along an fppf `G`-torsor `π : E ⟶ T`. -/
theorem IsFppfGTorsor.existsUnique_descend {S₀ : Scheme.{u}} {G T E : Over S₀}
    [GrpObj G] [ModObj G E] (π : E ⟶ T) [h : IsFppfGTorsor (G := G) π]
    {Z : Over S₀} (g : E ⟶ Z) (hInv : γ[G, E] ≫ g = snd G E ≫ g) :
    ∃! φ : T ⟶ Z, π ≫ φ = g := by
  have hFlat : Flat π.left := h.isFlat
  have hSurj : Surjective π.left := h.isSurjective
  have hLfp : LocallyOfFinitePresentation π.left := h.locallyOfFinitePresentation
  have hSheaf :
      Presieve.IsSheafFor (yoneda.obj Z.left) (Presieve.singleton π.left) :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology)
      (yoneda.obj Z.left)).isSheafFor_of_mem_precoverage
      (Scheme.Hom.singleton_mem_fppfPrecoverage π.left)
  have hCompat : ∀ {W : Scheme.{u}} (p₁ p₂ : W ⟶ E.left),
      p₁ ≫ π.left = p₂ ≫ π.left → p₁ ≫ g.left = p₂ ≫ g.left := by
    intro W p₁ p₂ hp
    let W' : Over S₀ := Over.mk (p₁ ≫ E.hom)
    have hW₂ : p₂ ≫ E.hom = p₁ ≫ E.hom := by
      rw [← π.w, ← Category.assoc, ← hp, Category.assoc]
    let p₁' : W' ⟶ E := Over.homMk p₁ rfl
    let p₂' : W' ⟶ E := Over.homMk p₂ hW₂
    have hp' : p₁' ≫ π = p₂' ≫ π := by ext; exact hp
    obtain ⟨m, hm, _⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) π p₁' p₂' hp'
    have hg : p₂' ≫ g = p₁' ≫ g := by
      rw [← hm]
      change (lift m p₁' ≫ γ[G, E]) ≫ g = p₁' ≫ g
      rw [Category.assoc, hInv, lift_snd_assoc]
    exact (congrArg CommaMorphism.left hg).symm
  obtain ⟨φScheme, hφScheme, hφScheme_uniq⟩ :=
    (Presieve.isSheafFor_singleton.mp hSheaf) g.left (fun p₁ p₂ hp => hCompat p₁ p₂ hp)
  change π.left ≫ φScheme = g.left at hφScheme
  have _ : Epi π.left := Flat.epi_of_flat_of_surjective π.left
  have hφ_w : φScheme ≫ Z.hom = T.hom := by
    apply (cancel_epi π.left).mp
    rw [← Category.assoc, hφScheme, g.w, π.w]
  refine ⟨Over.homMk φScheme hφ_w, by ext; exact hφScheme, fun ψ hψ => ?_⟩
  ext
  exact hφScheme_uniq ψ.left (congrArg CommaMorphism.left hψ)

end Stack

private theorem exists_principalCover_lift {r : ℕ} {v d : ℤ}
    {Q : StackOver S} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))) (Over.mk (𝟙 S))))
    {V : Scheme.{0}} (y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩) :
    let b := (StackOver.twoFibreProductSnd q a.classifying).left
    let π := a.pair.torsorObject.π
    let b₀ : V ⟶ a.pair.quotient.left := ((b.app ⟨op V⟩).toFunctor.obj y).down.as
    let W := pullback b₀ π.left
    let p : W ⟶ V := pullback.fst b₀ π.left
    let u : W ⟶ a.pair.torsorObject.E.left := pullback.snd b₀ π.left
    ∃ x : (a.principalCover q).X.toSchPseudofunctor.obj ⟨op W⟩,
      x.fst = ((a.mixed q).X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y ∧
      x.snd.down.as = u := by
  intro b π b₀ W p u
  let yW : (StackOver.twoFibreProduct q a.classifying).toOver.left.toSchPseudofunctor.obj ⟨op W⟩ :=
    ((StackOver.twoFibreProduct q a.classifying).toOver.left.toSchPseudofunctor.map
      p.op.toLoc).toFunctor.obj y
  have hcomm : ((b.app ⟨op W⟩).toFunctor.obj yW).down.as = u ≫ π.left := by
    have hnat := ((b.naturality p.op.toLoc).hom.toNatTrans.app y).eq
    change ((b.app ⟨op W⟩).toFunctor.obj yW).down.as = p ≫ b₀ at hnat
    exact hnat.trans pullback.condition
  let eobj : (StackOver.ofAlgSpace
      (Over.mk (Spaces.AlgSpace.ofScheme.map a.pair.torsorObject.E.hom))).X.toSchPseudofunctor.obj
      ⟨op W⟩ := ⟨⟨u⟩⟩
  let e : ((b.app ⟨op W⟩).toFunctor.obj yW) ≅
      ((overStackMap π).app ⟨op W⟩).toFunctor.obj eobj :=
    eqToIso (by
      change ULift.up (Discrete.mk ((b.app ⟨op W⟩).toFunctor.obj yW).down.as) =
        ULift.up (Discrete.mk (u ≫ π.left))
      exact congrArg (fun g => ULift.up (Discrete.mk g)) hcomm)
  exact ⟨⟨yW, eobj, e⟩, rfl, rfl⟩

private theorem actionQuotientUnderlyingTestMarking_base_hom
    (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (z : (stackActionQuotient G Z A).X.toSchPseudofunctor.CoGrothendieck) :
    let P := stackActionQuotientSlicePresentation G Z A
    let c := sliceExtensionTotalComparison P.1
    let R := c ⋙ P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
    (R.obj z).base.hom =
      (actionQuotientUnderlyingTestMarking G Z A).val.hom.app z ≫
        (stackActionQuotient G Z A).str z.fiber := by
  intro P c R
  rw [(actionQuotientUnderlyingTestMarking G Z A).property z]
  have hOV : (R.obj z).base = (c.obj z).base := Functor.congr_obj P.2.property (c.obj z)
  have hOver : ∀ {A₁ A₂ : Over S} (h : A₁ = A₂),
      A₁.hom = eqToHom (congrArg Over.left h) ≫ A₂.hom := by
    rintro A₁ _ rfl
    simp
  have h1 := hOver hOV
  have h2 : (c.obj z).base.hom = eqToHom z.fiber.2 ≫ (stackActionQuotient G Z A).str z.fiber := by
    rcases z with ⟨T, ⟨⟨B, fib⟩, hB⟩⟩
    change B.left = T at hB
    subst hB
    simp [c, SliceExtension.g, StackOver.str, stackActionQuotient, StackOver.ofSlice, sliceToBase]
    rfl
  rw [h1, h2, ← Category.assoc, eqToHom_trans]

private theorem map_const_naturality {C D E : Type*} [Category C] [Category D] [Category E]
    {R : C ⥤ D} {t : D} (ρ : R ⟶ (Functor.const C).obj t) (F : D ⥤ E)
    {y' y : C} (α : y' ⟶ y) :
    F.map (R.map α) ≫ F.map (ρ.app y) = F.map (ρ.app y') := by
  rw [← F.map_comp, ρ.naturality α]
  simp

private theorem torsor_const_natTrans_gauge {S₀ : Scheme.{0}}
    (G : Grp (Over S₀)) [IsCommMonObj G.X]
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {C : Type*} [Category C]
    (R : C ⥤ (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (t : (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (ρ₁ ρ₂ : R ⟶ (Functor.const C).obj t)
    (hbase_eq : ∀ y : C, (ρ₁.app y).base = (ρ₂.app y).base) :
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
    let U : Over S₀ := E.obj t
    letI : ModObj G.X U := t.fiber.act
    ∃ g : ∀ y : C, (R.obj y).base ⟶ G.X,
      (∀ y : C,
        ((R.obj y).fiber.π ≫ g y : E.obj (R.obj y) ⟶ G.X) • (E.map (ρ₂.app y) : E.obj (R.obj y) ⟶ U) =
          (E.map (ρ₁.app y) : E.obj (R.obj y) ⟶ U)) ∧
      (∀ {y' y : C} (α : y' ⟶ y), (R.map α).base ≫ g y = g y') := by
  intro E U
  let π : U ⟶ t.base := t.fiber.π
  let _ : ModObj G.X U := t.fiber.act
  have _ : IsFppfGTorsor (G := G.X) π := t.fiber.isTorsor
  let ρ₁E : ∀ y : C, E.obj (R.obj y) ⟶ U := fun y => E.map (ρ₁.app y)
  let ρ₂E : ∀ y : C, E.obj (R.obj y) ⟶ U := fun y => E.map (ρ₂.app y)
  have hpi_eq : ∀ y : C, ρ₂E y ≫ π = ρ₁E y ≫ π := by
    intro y
    have h1 := torsorTotalSpace_map_π (ρ₁.app y)
    have h2 := torsorTotalSpace_map_π (ρ₂.app y)
    change ρ₁E y ≫ π = (R.obj y).fiber.π ≫ (ρ₁.app y).base at h1
    change ρ₂E y ≫ π = (R.obj y).fiber.π ≫ (ρ₂.app y).base at h2
    rw [h1, h2, hbase_eq y]
  have hgauge_exists : ∀ y : C,
      let rObj := R.obj y
      let πr : E.obj rObj ⟶ rObj.base := rObj.fiber.π
      ∃ g : rObj.base ⟶ G.X, (πr ≫ g) • ρ₂E y = ρ₁E y := by
    intro y rObj πr
    let Pr : Over S₀ := E.obj rObj
    let _ : ModObj G.X Pr := rObj.fiber.act
    have _ : IsFppfGTorsor (G := G.X) πr := rObj.fiber.isTorsor
    obtain ⟨gP, hgP, _⟩ :=
      IsFppfGTorsor.existsUnique_smul_eq (G := G.X) π (ρ₂E y) (ρ₁E y) (hpi_eq y)
    have hgP_inv : γ[G.X, Pr] ≫ gP = snd G.X Pr ≫ gP := by
      have hpi_act : (γ[G.X, Pr] ≫ ρ₂E y) ≫ π = (γ[G.X, Pr] ≫ ρ₁E y) ≫ π := by
        rw [Category.assoc, Category.assoc, hpi_eq y]
      obtain ⟨u, _, hu_uniq⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G.X) π
        (γ[G.X, Pr] ≫ ρ₂E y) (γ[G.X, Pr] ≫ ρ₁E y) hpi_act
      have hL : (γ[G.X, Pr] ≫ gP) • (γ[G.X, Pr] ≫ ρ₂E y) = γ[G.X, Pr] ≫ ρ₁E y := by
        rw [← ModObj.comp_smul, hgP]
      have hR : (snd G.X Pr ≫ gP) • (γ[G.X, Pr] ≫ ρ₂E y) = γ[G.X, Pr] ≫ ρ₁E y := by
        have hγ : γ[G.X, Pr] = (fst G.X Pr) • (snd G.X Pr) := by
          change γ[G.X, Pr] = lift (fst G.X Pr) (snd G.X Pr) ≫ γ[G.X, Pr]
          rw [lift_fst_snd, Category.id_comp]
        have hmod₁ : γ[G.X, Pr] ≫ ρ₁E y = (fst G.X Pr) • (snd G.X Pr ≫ ρ₁E y) := by
          have _ : IsModHom G.X (ρ₁E y) := ((torsorTotalSpace G).map (ρ₁.app y)).isModHom
          rw [hγ, IsModHom.map_smul]
        have hmod₂ : γ[G.X, Pr] ≫ ρ₂E y = (fst G.X Pr) • (snd G.X Pr ≫ ρ₂E y) := by
          have _ : IsModHom G.X (ρ₂E y) := ((torsorTotalSpace G).map (ρ₂.app y)).isModHom
          rw [hγ, IsModHom.map_smul]
        rw [hmod₁, hmod₂, ← mul_smul, mul_comm, mul_smul, ← ModObj.comp_smul, hgP]
      exact (hu_uniq _ hL).trans (hu_uniq _ hR).symm
    obtain ⟨g, hg, _⟩ := IsFppfGTorsor.existsUnique_descend (G := G.X) πr gP hgP_inv
    exact ⟨g, by rw [hg]; exact hgP⟩
  choose gBase hgBase using hgauge_exists
  refine ⟨gBase, hgBase, fun {y' y} α => ?_⟩
  let r' := R.obj y'
  let r := R.obj y
  let Pr' : Over S₀ := E.obj r'
  let πr' : Pr' ⟶ r'.base := r'.fiber.π
  let πr : E.obj r ⟶ r.base := r.fiber.π
  let _ : ModObj G.X Pr' := r'.fiber.act
  have _ : IsFppfGTorsor (G := G.X) πr' := r'.fiber.isTorsor
  have hnat₁ : E.map (R.map α) ≫ ρ₁E y = ρ₁E y' := map_const_naturality ρ₁ E α
  have hnat₂ : E.map (R.map α) ≫ ρ₂E y = ρ₂E y' := map_const_naturality ρ₂ E α
  obtain ⟨u, _, hu_uniq⟩ :=
    IsFppfGTorsor.existsUnique_smul_eq (G := G.X) π (ρ₂E y') (ρ₁E y') (hpi_eq y')
  have hL : (πr' ≫ (R.map α).base ≫ gBase y) • ρ₂E y' = ρ₁E y' := by
    have hsq : πr' ≫ (R.map α).base = E.map (R.map α) ≫ πr :=
      (torsorTotalSpace_map_π (R.map α)).symm
    rw [← Category.assoc, hsq, Category.assoc, ← hnat₂, ← ModObj.comp_smul, hgBase y, hnat₁]
  have hR : (πr' ≫ gBase y') • ρ₂E y' = ρ₁E y' := hgBase y'
  have hEq : πr' ≫ (R.map α).base ≫ gBase y = πr' ≫ gBase y' :=
    (hu_uniq _ hL).trans (hu_uniq _ hR).symm
  have _ : Epi πr'.left := Flat.epi_of_flat_of_surjective πr'.left
  exact Over.OverMorphism.ext ((cancel_epi πr'.left).mp (congrArg CommaMorphism.left hEq))

private theorem factor_through_complex_of_retract
    (G : Grp (Over S)) [IsAffine G.X.left]
    (Y P₁ : Over S) [AlgebraicGeometry.IsIntegral P₁.left] [IsProper P₁.hom]
    (πP : P₁ ⟶ Y) (ΔP : Y ⟶ P₁) (hret : ΔP ≫ πP = 𝟙 Y)
    (gY : Y.left ⟶ G.X.left) (hgY_w : gY ≫ G.X.hom = Y.hom) :
    ∃ c : 𝟙_ (Over S) ⟶ G.X, Y.hom ≫ c.left = gY := by
  let gP₁ : P₁.left ⟶ Spec Γ(G.X.left, ⊤) := πP.left ≫ gY ≫ G.X.left.toSpecΓ
  obtain ⟨cSpec, hcSpec, _⟩ := hom_spec_factors_through_spec_complex P₁.hom gP₁
  let cScheme : S ⟶ G.X.left := cSpec ≫ inv G.X.left.toSpecΓ
  have h1 : P₁.hom ≫ cScheme = πP.left ≫ gY := by
    dsimp [cScheme]
    rw [← Category.assoc, hcSpec]
    dsimp [gP₁]
    rw [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hgY_const : Y.hom ≫ cScheme = gY := by
    calc Y.hom ≫ cScheme
        = (ΔP.left ≫ P₁.hom) ≫ cScheme := by rw [ΔP.w]
      _ = ΔP.left ≫ (P₁.hom ≫ cScheme) := Category.assoc _ _ _
      _ = ΔP.left ≫ πP.left ≫ gY := by rw [h1]
      _ = (ΔP ≫ πP).left ≫ gY := by rw [Over.comp_left, Category.assoc]
      _ = gY := by rw [hret, Over.id_left, Category.id_comp]
  have hc_w : cScheme ≫ G.X.hom = 𝟙 S := by
    have hcomp : P₁.hom ≫ (cScheme ≫ G.X.hom) = P₁.hom := by
      rw [← Category.assoc, h1, Category.assoc, hgY_w, πP.w]
    obtain ⟨u, _, hu_uniq⟩ := hom_spec_factors_through_spec_complex P₁.hom P₁.hom
    exact (hu_uniq (cScheme ≫ G.X.hom) hcomp).trans (hu_uniq (𝟙 S) (Category.comp_id _)).symm
  exact ⟨Over.homMk cScheme hc_w, hgY_const⟩

private theorem cover_comp_smul_iso {r : ℕ}
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    [ModObj T.X X.over] (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (B U : Over S) (Y₁ Y₂ : Over B.left)
    (cover₁ : U ⊗ X.over ⟶ (Over.map B.hom).obj Y₁)
    (cover₂ : U ⊗ X.over ⟶ (Over.map B.hom).obj Y₂)
    (c : 𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X)
    (α : Y₁ ≅ Y₁) (φ : Y₁ ≅ Y₂)
    (hα :
      let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
      letI : ModObj G.X X.over := Mod.scalarRestriction ρ.hom.hom X.over
      cover₁ ≫ (Over.map B.hom).map α.hom =
        lift (fst U X.over) (lift (toUnit (U ⊗ X.over) ≫ c) (snd U X.over) ≫ γ[G.X, X.over]) ≫
          cover₁)
    (hφ : cover₁ ≫ (Over.map B.hom).map φ.hom = cover₂)
    {Uw : Over S} (u₁ u₂ : Uw ⟶ U) (f₁ f₂ : Uw ⟶ X.over)
    (hu : u₁ = u₂) (hf : f₂ = ((toUnit Uw ≫ c) ≫ ρ.hom.hom) • f₁) :
    (lift u₁ f₁ ≫ cover₁).left ≫ (α.hom ≫ φ.hom).left = (lift u₂ f₂ ≫ cover₂).left := by
  let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
  let _ : ModObj G.X X.over := Mod.scalarRestriction ρ.hom.hom X.over
  change (lift u₁ f₁ ≫ cover₁).left ≫ ((Over.map B.hom).map (α.hom ≫ φ.hom)).left =
    (lift u₂ f₂ ≫ cover₂).left
  rw [← Over.comp_left]
  congr 1
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
    Category.assoc (lift u₁ f₁) cover₁, hα, Category.assoc, Category.assoc, hφ, ← Category.assoc]
  congr 1
  apply hom_ext
  · rw [Category.assoc, lift_fst, lift_fst, lift_fst, hu]
  · rw [Category.assoc, lift_snd, ← Category.assoc, comp_lift, ← Category.assoc,
      toUnit_unique (lift u₁ f₁ ≫ toUnit (U ⊗ X.over)) (toUnit Uw), lift_snd, lift_snd, hf]
    change lift (toUnit Uw ≫ c) f₁ ≫ ((ρ.hom.hom ▷ X.over) ≫ γ[T.X, X.over]) =
      lift ((toUnit Uw ≫ c) ≫ ρ.hom.hom) f₁ ≫ γ[T.X, X.over]
    rw [← Category.assoc, lift_whiskerRight]

private theorem mixedAssociatedBundleQuotientChart_yr_eq_of_const_gauge
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y₁ Y₂ : Over a.pair.quotient.left)
    (cover₁ : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y₁)
    (cover₂ : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y₂)
    (rep : (schemeActionEquivariantChowStack T X.over ρ).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
    (yr₁ : StackOver.Hom
      (a.mixed (stackActionQuotientForget _ (schemeActionEquivariantChowStack T X.over ρ).stack
        (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map a.pair.quotient.hom).obj Y₁)))
    (yr₂ : StackOver.Hom
      (a.mixed (stackActionQuotientForget _ (schemeActionEquivariantChowStack T X.over ρ).stack
        (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map a.pair.quotient.hom).obj Y₂)))
    (c : 𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X)
    (α : Y₁ ≅ Y₁) (φ : Y₁ ≅ Y₂)
    (hα :
      let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
      letI : ModObj G.X X.over := Mod.scalarRestriction ρ.hom.hom X.over
      cover₁ ≫ (Over.map a.pair.quotient.hom).map α.hom =
        lift (fst a.pair.torsorObject.E X.over)
          (lift (toUnit (a.pair.torsorObject.E ⊗ X.over) ≫ c) (snd a.pair.torsorObject.E X.over) ≫
            γ[G.X, X.over]) ≫
          cover₁)
    (hφ : cover₁ ≫ (Over.map a.pair.quotient.hom).map φ.hom = cover₂) :
    let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let Z := schemeActionEquivariantChowStack T X.over ρ
    let P := stackActionQuotientSlicePresentation G Z.stack Z.action
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G Z.stack Z.action
    let cF := map (a.toQuotient q).left
    let zF := map (a.principalProjection q).left
    let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let χ := Functor.isoWhiskerLeft (zF ⋙ cF)
      (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val
    letI := a.pair.torsorObject.act
    ∀ (ρ₁ ρ₂ : R ⟶ (Functor.const _).obj t)
      (sec₁ sec₂ : (zF ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (zF ⋙ R) ⋙ E),
      (∀ y, (ρ₁.app y).base = (ρ₂.app y).base) →
      (∀ y, (show E.obj (R.obj y) ⟶ G.X from (R.obj y).fiber.π ≫ toUnit (R.obj y).base ≫ c) •
          (show E.obj (R.obj y) ⟶ a.pair.torsorObject.E from E.map (ρ₂.app y)) =
          (show E.obj (R.obj y) ⟶ a.pair.torsorObject.E from E.map (ρ₁.app y))) →
      sec₁ ≫ Functor.whiskerLeft (zF ⋙ R) (torsorTotalProjection G) = 𝟙 _ →
      sec₂ ≫ Functor.whiskerLeft (zF ⋙ R) (torsorTotalProjection G) = 𝟙 _ →
      (∀ x,
        let w := W.obj (zF.obj x)
        let Uw := w.base.base
        let u := sec₁.app x ≫ E.map (ρ₁.app (zF.obj x))
        let y := coherentEquivariantMap_at G Z.action ((torsorTotalSpace G).obj w.base) Uw
          (sec₁.app x) w.fiber
        let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) => K.obj ⟨op Uw⟩) rep
        let f : Uw ⟶ X.over := ((eqToHom h).toFunctor.obj y).down.as
        u.left = χ.hom.app x ≫ x.fiber.snd.down.as ∧
        (lift u f ≫ cover₁).left = χ.hom.app x ≫ ((zF ⋙ map yr₁.left).obj x).fiber.down.as) →
      (∀ x,
        let w := W.obj (zF.obj x)
        let Uw := w.base.base
        let u := sec₂.app x ≫ E.map (ρ₂.app (zF.obj x))
        let y := coherentEquivariantMap_at G Z.action ((torsorTotalSpace G).obj w.base) Uw
          (sec₂.app x) w.fiber
        let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) => K.obj ⟨op Uw⟩) rep
        let f : Uw ⟶ X.over := ((eqToHom h).toFunctor.obj y).down.as
        u.left = χ.hom.app x ≫ x.fiber.snd.down.as ∧
        (lift u f ≫ cover₂).left = χ.hom.app x ≫ ((zF ⋙ map yr₂.left).obj x).fiber.down.as) →
      ∀ (V : Scheme.{0}) (y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩),
        ((yr₁.left.app ⟨op V⟩).toFunctor.obj y).down.as ≫ (α.hom ≫ φ.hom).left =
          ((yr₂.left.app ⟨op V⟩).toFunctor.obj y).down.as := by
  intro G Z P H q cF zF W R t E χ ρ₁ ρ₂ sec₁ sec₂ hbase_eq hgConst hsec₁ hsec₂ hpt₁ hpt₂ V y
  let B := a.pair.quotient
  let U := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  let _ := a.pair.torsorObject.act
  have _ : IsFppfGTorsor (G := G.X) π := a.pair.torsorObject.isTorsor
  let ρ₁E : ∀ y' : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck, E.obj (R.obj y') ⟶ U :=
    fun y' => E.map (ρ₁.app y')
  let ρ₂E : ∀ y' : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck, E.obj (R.obj y') ⟶ U :=
    fun y' => E.map (ρ₂.app y')
  have hyr_on_cover : ∀ x : (a.principalCover q).X.toSchPseudofunctor.CoGrothendieck,
      ((zF ⋙ map yr₁.left).obj x).fiber.down.as ≫ (α.hom ≫ φ.hom).left =
        ((zF ⋙ map yr₂.left).obj x).fiber.down.as := by
    intro x
    obtain ⟨hu₁, hcov₁⟩ := hpt₁ x
    obtain ⟨hu₂, hcov₂⟩ := hpt₂ x
    let y' := zF.obj x
    let w := W.obj y'
    let Uw : Over S := (R.obj y').base
    let Pr : Over S := E.obj (R.obj y')
    let _ : ModObj G.X Pr := w.base.fiber.act
    have _ : IsFppfGTorsor (G := G.X) w.base.fiber.π := w.base.fiber.isTorsor
    let s₁ : Uw ⟶ Pr := sec₁.app x
    let s₂ : Uw ⟶ Pr := sec₂.app x
    have hs₁ : s₁ ≫ w.base.fiber.π = 𝟙 Uw := congrArg (fun τ => τ.app x) hsec₁
    have hs₂ : s₂ ≫ w.base.fiber.π = 𝟙 Uw := congrArg (fun τ => τ.app x) hsec₂
    obtain ⟨m, hm, _⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G.X) w.base.fiber.π s₁ s₂
      (hs₁.trans hs₂.symm)
    have hu_eq : s₁ ≫ ρ₁E y' = s₂ ≫ ρ₂E y' := Over.OverMorphism.ext (hu₁.trans hu₂.symm)
    have hm_eq : m = toUnit Uw ≫ c := by
      have hmod₂ : (m • s₁) ≫ ρ₂E y' = m • (s₁ ≫ ρ₂E y') := by
        have _ : IsModHom G.X (ρ₂E y') := ((torsorTotalSpace G).map (ρ₂.app y')).isModHom
        exact IsModHom.map_smul (ρ₂E y') m s₁
      have h1 : m • (s₁ ≫ ρ₂E y') = s₁ ≫ ρ₁E y' := by rw [← hmod₂, hm, hu_eq]
      have h2 : (toUnit Uw ≫ c : Uw ⟶ G.X) • (s₁ ≫ ρ₂E y') = s₁ ≫ ρ₁E y' := by
        have hcomp := congrArg (s₁ ≫ ·) (hgConst y')
        change s₁ ≫ ((w.base.fiber.π ≫ toUnit Uw ≫ c : Pr ⟶ G.X) • ρ₂E y') = s₁ ≫ ρ₁E y' at hcomp
        rw [ModObj.comp_smul, ← Category.assoc, hs₁, Category.id_comp] at hcomp
        exact hcomp
      have hpi : (s₁ ≫ ρ₂E y') ≫ π = (s₁ ≫ ρ₁E y') ≫ π := by
        have ha := torsorTotalSpace_map_π (ρ₁.app y')
        have hb := torsorTotalSpace_map_π (ρ₂.app y')
        change ρ₁E y' ≫ π = w.base.fiber.π ≫ (ρ₁.app y').base at ha
        change ρ₂E y' ≫ π = w.base.fiber.π ≫ (ρ₂.app y').base at hb
        rw [Category.assoc, Category.assoc, ha, hb, hbase_eq y']
      obtain ⟨_, _, hk_uniq⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G.X) π
        (s₁ ≫ ρ₂E y') (s₁ ≫ ρ₁E y') hpi
      exact (hk_uniq m h1).trans (hk_uniq (toUnit Uw ≫ c) h2).symm
    let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) => K.obj ⟨op Uw⟩) rep
    let f₁ : Uw ⟶ X.over :=
      ((eqToHom h).toFunctor.obj (coherentEquivariantMap_at G Z.action
        ((torsorTotalSpace G).obj w.base) Uw s₁ w.fiber)).down.as
    let f₂ : Uw ⟶ X.over :=
      ((eqToHom h).toFunctor.obj (coherentEquivariantMap_at G Z.action
        ((torsorTotalSpace G).obj w.base) Uw s₂ w.fiber)).down.as
    have hf : f₂ = ((toUnit Uw ≫ c) ≫ ρ.hom.hom) • f₁ := by
      rw [← hm_eq]
      exact coherentEquivariantMap_at_smul_schemeAction T X.over ρ ((torsorTotalSpace G).obj w.base)
        Uw s₁ s₂ m hm rep w.fiber
    have hcov_comp := cover_comp_smul_iso X T ρ B U Y₁ Y₂ cover₁ cover₂ c α φ hα hφ
      (s₁ ≫ ρ₁E y') (s₂ ≫ ρ₂E y') f₁ f₂ hu_eq hf
    have hχ := congrArg (· ≫ (α.hom ≫ φ.hom).left) hcov₁
    rw [Category.assoc] at hχ
    exact (cancel_epi (χ.hom.app x)).mp (hχ.symm.trans (hcov_comp.trans hcov₂))
  obtain ⟨xFib, hxFst, _⟩ := exists_principalCover_lift a q y
  let b₀ : V ⟶ B.left :=
    (((StackOver.twoFibreProductSnd q a.classifying).left.app ⟨op V⟩).toFunctor.obj y).down.as
  let p : pullback b₀ π.left ⟶ V := pullback.fst b₀ π.left
  have _ : Flat π.left := IsFppfGTorsor.isFlat (G := G.X) (π := π)
  have _ : Surjective π.left := IsFppfGTorsor.isSurjective (G := G.X) (π := π)
  have _ : Flat p := MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_hasPullback b₀ π.left).flip inferInstance
  have _ : Surjective p := MorphismProperty.of_isPullback (P := @Surjective)
    (IsPullback.of_hasPullback b₀ π.left).flip inferInstance
  have _ : Epi p := Flat.epi_of_flat_of_surjective p
  apply (cancel_epi p).mp
  have hcov := hyr_on_cover ⟨pullback b₀ π.left, xFib⟩
  change ((yr₁.left.app ⟨op (pullback b₀ π.left)⟩).toFunctor.obj xFib.fst).down.as ≫
      (α.hom ≫ φ.hom).left =
    ((yr₂.left.app ⟨op (pullback b₀ π.left)⟩).toFunctor.obj xFib.fst).down.as at hcov
  have hnat₁ := ((yr₁.left.naturality p.op.toLoc).hom.toNatTrans.app y).eq
  have hnat₂ := ((yr₂.left.naturality p.op.toLoc).hom.toNatTrans.app y).eq
  change ((yr₁.left.app ⟨op (pullback b₀ π.left)⟩).toFunctor.obj
      (((a.mixed q).X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y)).down.as =
    p ≫ ((yr₁.left.app ⟨op V⟩).toFunctor.obj y).down.as at hnat₁
  change ((yr₂.left.app ⟨op (pullback b₀ π.left)⟩).toFunctor.obj
      (((a.mixed q).X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y)).down.as =
    p ≫ ((yr₂.left.app ⟨op V⟩).toFunctor.obj y).down.as at hnat₂
  rw [hxFst, hnat₁, hnat₂, Category.assoc] at hcov
  exact hcov

/-- Any base equivalence `br : Rep B ⟶ Rep B` compatible with `yr : a.mixed z ⟶ Rep Y` and a
`MixedAssociatedBundleQuotientChart` for an algebraic associated bundle `(Y, cover)` is the
identity on objects of `Rep B`. -/
theorem mixedAssociatedBundleQuotientChart_br_eq_id
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (rep : (schemeActionEquivariantChowStack T X.over ρ).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
    (br : StackOver.Hom (Rep a.pair.quotient) (Rep a.pair.quotient))
    (yr : StackOver.Hom
      (a.mixed (stackActionQuotientForget _ (schemeActionEquivariantChowStack T X.over ρ).stack
        (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map a.pair.quotient.hom).obj Y)))
    (hAss :
      letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X)
          (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y cover)
    (hChart : MixedAssociatedBundleQuotientChart a
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action
      X.over ((Over.map a.pair.quotient.hom).obj Y) rep cover yr)
    (hbrEquiv : ∀ V, ((br.left.app V).toFunctor).IsEquivalence)
    (hyrEquiv : ∀ V, ((yr.left.app V).toFunctor).IsEquivalence)
    (hyrBase : yr.left.vcomp (schemeStackMap Y.hom) =
      (StackOver.twoFibreProductSnd
        (stackActionQuotientForget _ (schemeActionEquivariantChowStack T X.over ρ).stack
          (schemeActionEquivariantChowStack T X.over ρ).action) a.classifying).left.vcomp br.left)
    (V : Scheme.{0}) (b : (schemeStack a.pair.quotient.left).toSchPseudofunctor.obj ⟨op V⟩) :
    ((br.left.app ⟨op V⟩).toFunctor.obj b).down.as = b.down.as := by
  let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
  let Z := schemeActionEquivariantChowStack T X.over ρ
  let q := stackActionQuotientForget G Z.stack Z.action
  let bZ := StackOver.twoFibreProductSnd q a.classifying
  let B := a.pair.quotient
  let U := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  let _ := a.pair.torsorObject.act
  have _ : IsFppfGTorsor (G := G.X) π := a.pair.torsorObject.isTorsor
  let bMap : B.left ⟶ B.left :=
    ((br.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩).down.as
  have hbr_apply : ∀ {V' : Scheme.{0}}
      (k : (schemeStack B.left).toSchPseudofunctor.obj ⟨op V'⟩),
      ((br.left.app ⟨op V'⟩).toFunctor.obj k).down.as = k.down.as ≫ bMap := by
    intro V' k
    have h := ((br.left.naturality k.down.as.op.toLoc).hom.toNatTrans.app
      (⟨⟨𝟙 B.left⟩⟩ : (schemeStack B.left).toSchPseudofunctor.obj ⟨op B.left⟩)).eq
    have hobj : ((schemeStack B.left).toSchPseudofunctor.map k.down.as.op.toLoc).toFunctor.obj
        (⟨⟨𝟙 B.left⟩⟩ : (schemeStack B.left).toSchPseudofunctor.obj ⟨op B.left⟩) = k := by
      rcases k with ⟨⟨k'⟩⟩
      change ULift.up (Discrete.mk (k' ≫ 𝟙 B.left)) = ULift.up (Discrete.mk k')
      rw [Category.comp_id]
    change ((br.left.app ⟨op V'⟩).toFunctor.obj
      (((schemeStack B.left).toSchPseudofunctor.map k.down.as.op.toLoc).toFunctor.obj
        ⟨⟨𝟙 B.left⟩⟩)).down.as = k.down.as ≫ bMap at h
    rw [hobj] at h
    exact h
  suffices hbMap : bMap = 𝟙 B.left by
    rw [hbr_apply b, hbMap, Category.comp_id]
  -- `bMap` is an isomorphism since `br` is an equivalence on `B.left`.
  have _ : IsIso bMap := by
    let _ := hbrEquiv ⟨op B.left⟩
    let F := (br.left.app ⟨op B.left⟩).toFunctor
    let invObj : (schemeStack B.left).toSchPseudofunctor.obj ⟨op B.left⟩ :=
      F.objPreimage ⟨⟨𝟙 B.left⟩⟩
    have hRight : invObj.down.as ≫ bMap = 𝟙 B.left := by
      have h1 := (F.objObjPreimageIso ⟨⟨𝟙 B.left⟩⟩).hom.eq
      rw [← hbr_apply invObj]
      exact h1
    have hLeft : bMap ≫ invObj.down.as = 𝟙 B.left := by
      have heq : F.obj ⟨⟨bMap ≫ invObj.down.as⟩⟩ = F.obj ⟨⟨𝟙 B.left⟩⟩ := by
        have h1 : (F.obj ⟨⟨bMap ≫ invObj.down.as⟩⟩).down.as = (F.obj ⟨⟨𝟙 B.left⟩⟩).down.as := by
          rw [hbr_apply, hbr_apply, Category.assoc, hRight, Category.comp_id, Category.id_comp]
        cases hobj1 : F.obj ⟨⟨bMap ≫ invObj.down.as⟩⟩ with
        | up d1 =>
          cases d1 with
          | mk m1 =>
            cases hobj2 : F.obj ⟨⟨𝟙 B.left⟩⟩ with
            | up d2 =>
              cases d2 with
              | mk m2 =>
                rw [hobj1, hobj2] at h1
                exact congrArg (fun g => ULift.up (Discrete.mk g)) h1
      have hpre := F.preimage (eqToHom heq)
      exact hpre.eq
    exact ⟨⟨invObj.down.as, hLeft, hRight⟩⟩
  -- Pick `y₀` over `Y.left` with `yr y₀ = 𝟙 Y.left`.
  let _ := hyrEquiv ⟨op Y.left⟩
  let y₀ : (a.mixed q).X.toSchPseudofunctor.obj ⟨op Y.left⟩ :=
    (yr.left.app ⟨op Y.left⟩).toFunctor.objPreimage ⟨⟨𝟙 Y.left⟩⟩
  have hyr₀ : ((yr.left.app ⟨op Y.left⟩).toFunctor.obj y₀).down.as = 𝟙 Y.left :=
    ((yr.left.app ⟨op Y.left⟩).toFunctor.objObjPreimageIso ⟨⟨𝟙 Y.left⟩⟩).hom.eq
  have hbZ₀_comp : ((bZ.left.app ⟨op Y.left⟩).toFunctor.obj y₀).down.as ≫ bMap = Y.hom := by
    have h1 := congrArg (fun (F : (a.mixed q).X.toSchPseudofunctor ⟶
        (schemeStack B.left).toSchPseudofunctor) => ((F.app ⟨op Y.left⟩).toFunctor.obj y₀).down.as)
      hyrBase
    change ((yr.left.app ⟨op Y.left⟩).toFunctor.obj y₀).down.as ≫ Y.hom =
      ((br.left.app ⟨op Y.left⟩).toFunctor.obj
        ((bZ.left.app ⟨op Y.left⟩).toFunctor.obj y₀)).down.as at h1
    rw [hyr₀, Category.id_comp, hbr_apply] at h1
    exact h1.symm
  let b₀ : Y.left ⟶ B.left := ((bZ.left.app ⟨op Y.left⟩).toFunctor.obj y₀).down.as
  have hb₀ : b₀ = Y.hom ≫ inv bMap := by
    rw [← hbZ₀_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  -- Lift `y₀` along the fppf cover `p : pullback b₀ π.left ⟶ Y.left` to `a.principalCover q`.
  obtain ⟨x₀Fib, hxFst, hxSnd⟩ := exists_principalCover_lift a q y₀
  let W := pullback b₀ π.left
  let p : W ⟶ Y.left := pullback.fst b₀ π.left
  let u₀ : W ⟶ U.left := pullback.snd b₀ π.left
  let x₀ : (a.principalCover q).X.toSchPseudofunctor.CoGrothendieck := ⟨W, x₀Fib⟩
  -- Unpack `hChart` at `x₀` and compose with `Y.hom`.
  obtain ⟨ρc, sectionMap, _, _, hpt⟩ :=
    MixedAssociatedBundleQuotientChart.unfold a Z.stack Z.action X.over _ rep cover yr hChart
  obtain ⟨hu_eq, hcov_eq⟩ := hpt x₀
  obtain ⟨hpb, _⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAss
  have hcovY : cover.left ≫ Y.hom = (fst U X.over).left ≫ π.left :=
    congrArg CommaMorphism.left hpb.w
  let χ := Functor.isoWhiskerLeft
    (map (a.principalProjection q).left ⋙ map (a.toQuotient q).left)
    (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val
  have hcomp_eq : χ.hom.app x₀ ≫ (x₀.fiber.snd.down.as ≫ π.left) =
      χ.hom.app x₀ ≫ (((map (a.principalProjection q).left ⋙ map yr.left).obj x₀).fiber.down.as ≫
        Y.hom) := by
    have h1 := congrArg (· ≫ Y.hom) hcov_eq
    rw [Category.assoc] at h1
    have h2 : ∀ f : _ ⟶ X.over, (lift (sectionMap.app x₀ ≫
        (torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X).map
          (ρc.app ((map (a.principalProjection q).left).obj x₀))) f ≫ cover).left ≫ Y.hom =
        χ.hom.app x₀ ≫ x₀.fiber.snd.down.as ≫ π.left := by
      intro f
      rw [Over.comp_left, Category.assoc, hcovY, ← Category.assoc, ← Over.comp_left, lift_fst,
        hu_eq, Category.assoc]
    exact (h2 _).symm.trans h1
  have hcancel : x₀.fiber.snd.down.as ≫ π.left =
      ((map (a.principalProjection q).left ⋙ map yr.left).obj x₀).fiber.down.as ≫ Y.hom :=
    (cancel_epi (χ.hom.app x₀)).mp hcomp_eq
  -- Use `hxFst` and `hxSnd` to get `p ≫ b₀ = p ≫ b₀ ≫ bMap`.
  have hW_eq : p ≫ b₀ = p ≫ b₀ ≫ bMap := by
    have hyr_x₀ : ((map (a.principalProjection q).left ⋙ map yr.left).obj x₀).fiber.down.as = p := by
      change ((yr.left.app ⟨op W⟩).toFunctor.obj x₀Fib.fst).down.as = p
      have hnat := ((yr.left.naturality p.op.toLoc).hom.toNatTrans.app y₀).eq
      change ((yr.left.app ⟨op W⟩).toFunctor.obj
          (((a.mixed q).X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y₀)).down.as =
        p ≫ ((yr.left.app ⟨op Y.left⟩).toFunctor.obj y₀).down.as at hnat
      rw [hxFst, hnat, hyr₀, Category.comp_id]
    have h3 : u₀ ≫ π.left = p ≫ Y.hom := by
      change x₀Fib.snd.down.as ≫ π.left =
        ((map (a.principalProjection q).left ⋙ map yr.left).obj x₀).fiber.down.as ≫ Y.hom at hcancel
      rw [hxSnd, hyr_x₀] at hcancel
      exact hcancel
    rw [← hbZ₀_comp] at h3
    change u₀ ≫ π.left = p ≫ b₀ ≫ bMap at h3
    exact (pullback.condition (f := b₀) (g := π.left)).trans h3
  -- Pull back `p : W ⟶ Y.left` along `cover.left : (U ⊗ X.over).left ⟶ Y.left` to get an `Epi`.
  let W' := pullback cover.left p
  let r : W' ⟶ (U ⊗ X.over).left := pullback.fst cover.left p
  let r' : W' ⟶ W := pullback.snd cover.left p
  have _ : Flat π.left := IsFppfGTorsor.isFlat (G := G.X) (π := π)
  have _ : Surjective π.left := IsFppfGTorsor.isSurjective (G := G.X) (π := π)
  have _ : Flat p := MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_hasPullback b₀ π.left).flip inferInstance
  have _ : Surjective p := MorphismProperty.of_isPullback (P := @Surjective)
    (IsPullback.of_hasPullback b₀ π.left).flip inferInstance
  have _ : Flat r := MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_hasPullback cover.left p).flip inferInstance
  have _ : Surjective r := MorphismProperty.of_isPullback (P := @Surjective)
    (IsPullback.of_hasPullback cover.left p).flip inferInstance
  have hpbUX : IsPullback (fst U X.over).left (snd U X.over).left U.hom X.over.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk (fst U X.over) (snd U X.over))
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct U X.over)
  have _ : Flat X.over.hom := inferInstanceAs (Flat X.structureMap)
  have _ : Surjective X.over.hom :=
    ⟨fun y => let ⟨x⟩ := (inferInstance : Nonempty X.scheme); ⟨x, Subsingleton.elim _ y⟩⟩
  have _ : Flat (fst U X.over).left :=
    MorphismProperty.of_isPullback (P := @Flat) hpbUX.flip inferInstance
  have _ : Surjective (fst U X.over).left :=
    MorphismProperty.of_isPullback (P := @Surjective) hpbUX.flip inferInstance
  have hcomp_eq' : r' ≫ p ≫ b₀ = r ≫ (fst U X.over).left ≫ π.left ≫ inv bMap := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc, hb₀, ← Category.assoc cover.left,
      hcovY, Category.assoc]
  have _ : Flat (r' ≫ p ≫ b₀) := by
    rw [hcomp_eq']
    infer_instance
  have _ : Surjective (r' ≫ p ≫ b₀) := by
    rw [hcomp_eq']
    infer_instance
  have _ : Epi (r' ≫ p ≫ b₀) := Flat.epi_of_flat_of_surjective (r' ≫ p ≫ b₀)
  have hfinal : (r' ≫ p ≫ b₀) ≫ 𝟙 B.left = (r' ≫ p ≫ b₀) ≫ bMap := by
    rw [Category.comp_id, Category.assoc, Category.assoc, ← hW_eq]
  exact ((cancel_epi (r' ≫ p ≫ b₀)).mp hfinal).symm

/-- Two lifts over the same mixed quotient differ by a constant torus element
when its representing scheme is a retract of a proper integral scheme. -/
theorem mixedTorsorGauge_constant
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y₁ : Over a.pair.quotient.left)
    (yr₁ : StackOver.Hom
      (a.mixed (stackActionQuotientForget _ (schemeActionEquivariantChowStack T X.over ρ).stack
        (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map a.pair.quotient.hom).obj Y₁)))
    (hyr₁Equiv : ∀ V, ((yr₁.left.app V).toFunctor).IsEquivalence)
    (P₁ : Over S) [AlgebraicGeometry.IsIntegral P₁.left] [IsProper P₁.hom]
    (πP : P₁ ⟶ (Over.map a.pair.quotient.hom).obj Y₁)
    (ΔP : (Over.map a.pair.quotient.hom).obj Y₁ ⟶ P₁)
    (hret : ΔP ≫ πP = 𝟙 _) :
  let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
  let Z := schemeActionEquivariantChowStack T X.over ρ
  let q := stackActionQuotientForget G Z.stack Z.action
  let B := a.pair.quotient
  let U := a.pair.torsorObject.E
  letI := a.pair.torsorObject.act
  let P := stackActionQuotientSlicePresentation G Z.stack Z.action
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let cF := map (a.toQuotient q).left
  let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
  let t : H.CoGrothendieck := ⟨B, a.pair.torsorObject⟩
  let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
  ∀ (ρ₁ ρ₂ : R ⟶ (Functor.const _).obj t),
    (∀ x, (totalProj H).IsHomLift (show x.base ⟶ B.left from x.fiber.snd.down.as) (ρ₁.app x)) →
    (∀ x, (totalProj H).IsHomLift (show x.base ⟶ B.left from x.fiber.snd.down.as) (ρ₂.app x)) →
    (∀ y, (ρ₁.app y).base = (ρ₂.app y).base) ∧
    ∃ c : 𝟙_ (Over S) ⟶ G.X, ∀ y : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck,
      (show E.obj (R.obj y) ⟶ G.X from (R.obj y).fiber.π ≫ toUnit (R.obj y).base ≫ c) •
          (show E.obj (R.obj y) ⟶ U from E.map (ρ₂.app y)) =
        (show E.obj (R.obj y) ⟶ U from E.map (ρ₁.app y)) := by
  intro G Z q B U P H cF W R t E ρ₁ ρ₂ hlift₁ hlift₂
  let _ := a.pair.torsorObject.act
  let χM := Functor.isoWhiskerLeft cF (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val
  -- For every object `y` of `a.mixed q`, compare `ρ₁.app y` and `ρ₂.app y` via a unique gauge `gBase y : (R.obj y).base ⟶ G.X`.
  have hbase_eq : ∀ y, (ρ₁.app y).base = (ρ₂.app y).base := by
    intro y
    apply Over.OverMorphism.ext
    have h1 := CategoryTheory.IsHomLift.fac' (p := totalProj H)
      (show y.base ⟶ B.left from y.fiber.snd.down.as) (ρ₁.app y)
    have h2 := CategoryTheory.IsHomLift.fac' (p := totalProj H)
      (show y.base ⟶ B.left from y.fiber.snd.down.as) (ρ₂.app y)
    exact h1.trans h2.symm
  obtain ⟨gBase, hgBase, hgBase_nat⟩ := torsor_const_natTrans_gauge G R t ρ₁ ρ₂ hbase_eq
  -- Define `gObj y : y.base ⟶ G.X.left` and check its naturality in `y`.
  let gObj : ∀ y : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck, y.base ⟶ G.X.left :=
    fun y => (χM.inv.app y) ≫ (gBase y).left
  have hgObj_nat : ∀ {y' y : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck} (α : y' ⟶ y),
      α.base ≫ gObj y = gObj y' := by
    intro y' y α
    dsimp [gObj]
    have hnatχ := χM.inv.naturality α
    change α.base ≫ χM.inv.app y = χM.inv.app y' ≫ (R.map α).base.left at hnatχ
    rw [← Category.assoc, hnatχ, Category.assoc, ← Over.comp_left, hgBase_nat α]
  have hbase_hom : ∀ y : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck,
      (R.obj y).base.hom = χM.hom.app y ≫ (a.mixed q).str y.fiber := by
    intro y
    have h1 := actionQuotientUnderlyingTestMarking_base_hom G Z.stack Z.action (cF.obj y)
    have hstr := (a.toQuotient q).str_app y.base y.fiber
    exact h1.trans (congrArg (χM.hom.app y ≫ ·) hstr)
  -- Evaluate at `y₀` over `Y₁.left` with `yr₁ y₀ = 𝟙 Y₁.left`, giving `gY : Y₁.left ⟶ G.X.left`.
  let _ := hyr₁Equiv ⟨op Y₁.left⟩
  let y₀Fib : (a.mixed q).X.toSchPseudofunctor.obj ⟨op Y₁.left⟩ :=
    (yr₁.left.app ⟨op Y₁.left⟩).toFunctor.objPreimage ⟨⟨𝟙 Y₁.left⟩⟩
  have hyr₁₀ : ((yr₁.left.app ⟨op Y₁.left⟩).toFunctor.obj y₀Fib).down.as = 𝟙 Y₁.left :=
    ((yr₁.left.app ⟨op Y₁.left⟩).toFunctor.objObjPreimageIso ⟨⟨𝟙 Y₁.left⟩⟩).hom.eq
  let y₀ : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck := ⟨Y₁.left, y₀Fib⟩
  let gY : Y₁.left ⟶ G.X.left := gObj y₀
  have hgY_w : gY ≫ G.X.hom = ((Over.map B.hom).obj Y₁).hom := by
    have h1 : gObj y₀ ≫ G.X.hom = χM.inv.app y₀ ≫ (R.obj y₀).base.hom := by
      dsimp [gObj]
      rw [Category.assoc, (gBase y₀).w]
    have hstr : (a.mixed q).str y₀Fib = ((Over.map B.hom).obj Y₁).hom := by
      have h := yr₁.str_app Y₁.left y₀Fib
      change ((yr₁.left.app ⟨op Y₁.left⟩).toFunctor.obj y₀Fib).down.as ≫
          ((Over.map B.hom).obj Y₁).hom = (a.mixed q).str y₀Fib at h
      rw [hyr₁₀, Category.id_comp] at h
      exact h.symm
    rw [h1, hbase_hom y₀, ← Category.assoc, χM.inv_hom_id_app, Category.id_comp, hstr]
  -- Show `gY` is constant by factoring `πP.left ≫ gY` through `P₁.hom : P₁.left ⟶ S`.
  have _ : IsAffine G.X.left :=
    inferInstanceAs (IsAffine (TauCeti.DiagonalizableGroup.groupScheme ℂ
      (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin r)))).X.left)
  obtain ⟨c, hgY_const⟩ := factor_through_complex_of_retract G ((Over.map B.hom).obj Y₁) P₁
    πP ΔP hret gY hgY_w
  let cScheme : S ⟶ G.X.left := c.left
  -- Check `gObj y = yr₁(y) ≫ gY` for every `y`, hence `gBase y = toUnit (R.obj y).base ≫ c`.
  have hgBase_const : ∀ y : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck,
      gBase y = toUnit (R.obj y).base ≫ c := by
    intro y
    let V := y.base
    let hy : V ⟶ Y₁.left := ((yr₁.left.app ⟨op V⟩).toFunctor.obj y.fiber).down.as
    let yPull : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩ :=
      ((a.mixed q).X.toSchPseudofunctor.map hy.op.toLoc).toFunctor.obj y₀Fib
    have hyr_eq : ((yr₁.left.app ⟨op V⟩).toFunctor.obj yPull).down.as = hy := by
      have hnat := ((yr₁.left.naturality hy.op.toLoc).hom.toNatTrans.app y₀Fib).eq
      change ((yr₁.left.app ⟨op V⟩).toFunctor.obj yPull).down.as =
        hy ≫ ((yr₁.left.app ⟨op Y₁.left⟩).toFunctor.obj y₀Fib).down.as at hnat
      rw [hnat, hyr₁₀, Category.comp_id]
    have hiso : Nonempty (y.fiber ≅ yPull) := by
      let _ := hyr₁Equiv ⟨op V⟩
      let F := (yr₁.left.app ⟨op V⟩).toFunctor
      have hF : F.obj y.fiber = F.obj yPull := by
        have hm : (F.obj y.fiber).down.as = (F.obj yPull).down.as := hyr_eq.symm
        cases h1 : F.obj y.fiber with
        | up d1 =>
          cases d1 with
          | mk m1 =>
            cases h2 : F.obj yPull with
            | up d2 =>
              cases d2 with
              | mk m2 =>
                rw [h1, h2] at hm
                exact congrArg (fun g => ULift.up (Discrete.mk g)) hm
      exact ⟨F.preimageIso (eqToIso hF)⟩
    obtain ⟨e⟩ := hiso
    have hg_eq : gObj y = hy ≫ gY := by
      let m₁ : (⟨V, y.fiber⟩ : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨V, yPull⟩ :=
        ⟨𝟙 V, e.hom ≫ ((a.mixed q).X.toSchPseudofunctor.mapId ⟨op V⟩).inv.toNatTrans.app yPull⟩
      let m₂ : (⟨V, yPull⟩ : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck) ⟶ y₀ :=
        ⟨hy, 𝟙 yPull⟩
      have h1 := hgObj_nat m₁
      have h2 := hgObj_nat m₂
      change 𝟙 V ≫ gObj ⟨V, yPull⟩ = gObj y at h1
      rw [Category.id_comp] at h1
      exact h1.symm.trans h2.symm
    apply Over.OverMorphism.ext
    have hleft : (gBase y).left = χM.hom.app y ≫ gObj y := by
      dsimp [gObj]
      rw [← Category.assoc, χM.hom_inv_id_app]
      exact (Category.id_comp _).symm
    have hcomp_c : (gBase y).left = (R.obj y).base.hom ≫ cScheme := by
      have hstr : hy ≫ ((Over.map B.hom).obj Y₁).hom = (a.mixed q).str y.fiber :=
        yr₁.str_app V y.fiber
      calc (gBase y).left
          = χM.hom.app y ≫ hy ≫ ((Over.map B.hom).obj Y₁).hom ≫ cScheme := by
            rw [hleft, hg_eq, ← hgY_const]
        _ = (χM.hom.app y ≫ hy ≫ ((Over.map B.hom).obj Y₁).hom) ≫ cScheme := by
            rw [Category.assoc, Category.assoc]
        _ = (R.obj y).base.hom ≫ cScheme := by
            rw [hstr, ← hbase_hom y]
    exact hcomp_c
  refine ⟨hbase_eq,c,?_⟩
  intro y
  rw [← hgBase_const y]
  exact hgBase y

/-- Given two `MixedAssociatedBundleQuotientChart` witnesses for algebraic associated bundles
`(Y₁, cover₁)` and `(Y₂, cover₂)` and an integral proper scheme `P₁` equipped with a retraction to
`Y₁`, there is a constant torus point `c : 1 ⟶ G` such that `yr₂` equals `yr₁` composed with the
fibrewise `c`-twist on `Y₁` and the unique associated-bundle isomorphism `φ : Y₁ ≅ Y₂`. -/
theorem mixedAssociatedBundleQuotientChart_yr_eq_of_retract
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y₁ Y₂ : Over a.pair.quotient.left)
    (cover₁ : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y₁)
    (cover₂ : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y₂)
    (rep₁ rep₂ : (schemeActionEquivariantChowStack T X.over ρ).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
    (yr₁ : StackOver.Hom
      (a.mixed (stackActionQuotientForget _ (schemeActionEquivariantChowStack T X.over ρ).stack
        (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map a.pair.quotient.hom).obj Y₁)))
    (yr₂ : StackOver.Hom
      (a.mixed (stackActionQuotientForget _ (schemeActionEquivariantChowStack T X.over ρ).stack
        (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map a.pair.quotient.hom).obj Y₂)))
    (hAss₁ :
      letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X)
          (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y₁ cover₁)
    (hAss₂ :
      letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X)
          (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y₂ cover₂)
    (hChart₁ : MixedAssociatedBundleQuotientChart a
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action
      X.over ((Over.map a.pair.quotient.hom).obj Y₁) rep₁ cover₁ yr₁)
    (hChart₂ : MixedAssociatedBundleQuotientChart a
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action
      X.over ((Over.map a.pair.quotient.hom).obj Y₂) rep₂ cover₂ yr₂)
    (hyr₁Equiv : ∀ V, ((yr₁.left.app V).toFunctor).IsEquivalence)
    (P₁ : Over S) [AlgebraicGeometry.IsIntegral P₁.left] [IsProper P₁.hom]
    (πP : P₁ ⟶ (Over.map a.pair.quotient.hom).obj Y₁)
    (ΔP : (Over.map a.pair.quotient.hom).obj Y₁ ⟶ P₁)
    (hret : ΔP ≫ πP = 𝟙 _) :
    let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    letI := a.pair.torsorObject.act
    letI : ModObj G.X X.over := Mod.scalarRestriction ρ.hom.hom X.over
    haveI : IsFppfGTorsor (G := G.X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
    let φ := (isAlgebraicAssociatedBundle_existsUnique_iso hAss₁ hAss₂).choose
    ∃ c : 𝟙_ (Over S) ⟶ G.X,
      let α := (associatedBundle_smul_aut hAss₁ c).choose
      ∀ (V : Scheme.{0})
        (y : (a.mixed (stackActionQuotientForget G
          (schemeActionEquivariantChowStack T X.over ρ).stack
          (schemeActionEquivariantChowStack T X.over ρ).action)).X.toSchPseudofunctor.obj ⟨op V⟩),
        ((yr₁.left.app ⟨op V⟩).toFunctor.obj y).down.as ≫ (α.hom ≫ φ.hom).left =
          ((yr₂.left.app ⟨op V⟩).toFunctor.obj y).down.as := by
  let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
  let Z := schemeActionEquivariantChowStack T X.over ρ
  let q := stackActionQuotientForget G Z.stack Z.action
  let B := a.pair.quotient
  let U := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  let _ := a.pair.torsorObject.act
  let _ : ModObj G.X X.over := Mod.scalarRestriction ρ.hom.hom X.over
  have _ : IsFppfGTorsor (G := G.X) π := a.pair.torsorObject.isTorsor
  let φ : Y₁ ≅ Y₂ := (isAlgebraicAssociatedBundle_existsUnique_iso hAss₁ hAss₂).choose
  have hφ : cover₁ ≫ (Over.map B.hom).map φ.hom = cover₂ :=
    (isAlgebraicAssociatedBundle_existsUnique_iso hAss₁ hAss₂).choose_spec.1
  let P := stackActionQuotientSlicePresentation G Z.stack Z.action
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let cF := map (a.toQuotient q).left
  let zF := map (a.principalProjection q).left
  let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
  let t : H.CoGrothendieck := ⟨B, a.pair.torsorObject⟩
  let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
  obtain ⟨ρ₁, sec₁, hlift₁, hsec₁, hpt₁⟩ :=
    MixedAssociatedBundleQuotientChart.unfold a Z.stack Z.action X.over _ rep₁ cover₁ yr₁ hChart₁
  obtain ⟨ρ₂, sec₂, hlift₂, hsec₂, hpt₂⟩ :=
    MixedAssociatedBundleQuotientChart.unfold a Z.stack Z.action X.over _ rep₂ cover₂ yr₂ hChart₂
  obtain ⟨hbase_eq,c,hgConst⟩ := mixedTorsorGauge_constant X T ρ a Y₁ yr₁ hyr₁Equiv
    P₁ πP ΔP hret ρ₁ ρ₂ hlift₁ hlift₂
  let α : Y₁ ≅ Y₁ := (associatedBundle_smul_aut hAss₁ c).choose
  have hα : cover₁ ≫ (Over.map B.hom).map α.hom =
      lift (fst U X.over) (lift (toUnit (U ⊗ X.over) ≫ c) (snd U X.over) ≫ γ[G.X, X.over]) ≫
        cover₁ :=
    (associatedBundle_smul_aut hAss₁ c).choose_spec.1
  have hrep : rep₁ = rep₂ := Subsingleton.elim rep₁ rep₂
  subst hrep
  exact ⟨c, mixedAssociatedBundleQuotientChart_yr_eq_of_const_gauge X T ρ a Y₁ Y₂ cover₁ cover₂
    rep₁ yr₁ yr₂ c α φ hα hφ ρ₁ ρ₂ sec₁ sec₂ hbase_eq hgConst hsec₁ hsec₂ hpt₁ hpt₂⟩

/-- Given two `IsStableMapMixedEvaluationProduct` witnesses for algebraic associated bundles
`(Y₁, cover₁)` and `(Y₂, cover₂)` with `MixedAssociatedBundleQuotientChart` charts and integral
projective product `P₁`, there exists a constant torus point `c : 1 ⟶ G` such that the induced
automorphism `α ≫ φ : Y₁ ≅ Y₂` (product map `ψP : P₁ ⟶ P₂`) intertwines `ev₁` and `ev₂` on all
objects. Works uniformly for both `n = 0` and `n ≥ 1`. -/
theorem stage_ev_eq_of_mixedEvaluationProduct
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y₁ Y₂ : Over a.pair.quotient.left)
    (cover₁ : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y₁)
    (cover₂ : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y₂)
    (rep₁ rep₂ : (schemeActionEquivariantChowStack T X.over ρ).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
    (hAss₁ :
      letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X)
          (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y₁ cover₁)
    (hAss₂ :
      letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X)
          (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y₂ cover₂)
    [AlgebraicGeometry.IsIntegral ((Over.map a.pair.quotient.hom).obj (∏ᶜ fun _ : Fin n => Y₁)).left]
    [IsProjective ((Over.map a.pair.quotient.hom).obj (∏ᶜ fun _ : Fin n => Y₁)).hom]
    (hM hP₁ hP₂ br₁ br₂ yr₁ yr₂ ev₁ ev₂)
    (hChart₁ : MixedAssociatedBundleQuotientChart a
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action
      X.over ((Over.map a.pair.quotient.hom).obj Y₁) rep₁ cover₁ yr₁)
    (hChart₂ : MixedAssociatedBundleQuotientChart a
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action
      X.over ((Over.map a.pair.quotient.hom).obj Y₂) rep₂ cover₂ yr₂)
    (marks₁ : IsStableMapMixedEvaluationProduct X T hT ρ n β a a.pair.quotient Y₁ hM hP₁ br₁ yr₁ ev₁)
    (marks₂ : IsStableMapMixedEvaluationProduct X T hT ρ n β a a.pair.quotient Y₂ hM hP₂ br₂ yr₂ ev₂) :
    let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    letI := a.pair.torsorObject.act
    letI : ModObj G.X X.over := Mod.scalarRestriction ρ.hom.hom X.over
    haveI : IsFppfGTorsor (G := G.X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
    let φ := (isAlgebraicAssociatedBundle_existsUnique_iso hAss₁ hAss₂).choose
    ∃ c : 𝟙_ (Over S) ⟶ G.X,
      let α := (associatedBundle_smul_aut hAss₁ c).choose
      let ψP := (Over.map a.pair.quotient.hom).map (Limits.Pi.map fun _ : Fin n => α.hom ≫ φ.hom)
      ∀ (W : Scheme.{0})
        (x : (a.mixed (stackActionQuotientForget G
          (stableMapEquivariantChowStack X T hT n β ρ).stack
          (stableMapEquivariantChowStack X T hT n β ρ).action)).X.toSchPseudofunctor.obj ⟨op W⟩),
        ((schemeStackMap ψP.left).app ⟨op W⟩).toFunctor.obj
          ((ev₁.left.app ⟨op W⟩).toFunctor.obj x) = (ev₂.left.app ⟨op W⟩).toFunctor.obj x := by
  let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
  let B := a.pair.quotient
  let _ := a.pair.torsorObject.act
  let _ : ModObj G.X X.over := Mod.scalarRestriction ρ.hom.hom X.over
  have _ : IsFppfGTorsor (G := G.X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  let φ := (isAlgebraicAssociatedBundle_existsUnique_iso hAss₁ hAss₂).choose
  obtain ⟨hbr₁, hyr₁, hyrBase₁, _, hevBase₁, hevMarks₁⟩ := marks₁
  obtain ⟨hbr₂, hyr₂, hyrBase₂, _, hevBase₂, hevMarks₂⟩ := marks₂
  have hbr₁_id := mixedAssociatedBundleQuotientChart_br_eq_id X T ρ a Y₁ cover₁ rep₁ br₁ yr₁
    hAss₁ hChart₁ hbr₁ hyr₁ hyrBase₁
  have hbr₂_id := mixedAssociatedBundleQuotientChart_br_eq_id X T ρ a Y₂ cover₂ rep₂ br₂ yr₂
    hAss₂ hChart₂ hbr₂ hyr₂ hyrBase₂
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun W x => ?_⟩
    let α := (associatedBundle_smul_aut hAss₁ (1 : 𝟙_ (Over S) ⟶ G.X)).choose
    let ψP := (Over.map B.hom).map (Limits.Pi.map fun _ : Fin 0 => α.hom ≫ φ.hom)
    let f₁ : W ⟶ (∏ᶜ fun _ : Fin 0 => Y₁).left := ((ev₁.left.app ⟨op W⟩).toFunctor.obj x).down.as
    let f₂ : W ⟶ (∏ᶜ fun _ : Fin 0 => Y₂).left := ((ev₂.left.app ⟨op W⟩).toFunctor.obj x).down.as
    have hfB₁ : f₁ ≫ (∏ᶜ fun _ : Fin 0 => Y₁).hom =
        (((StackOver.twoFibreProductSnd _ a.classifying).left.app ⟨op W⟩).toFunctor.obj x).down.as := by
      have h1 := congrArg (fun F => ((F.app ⟨op W⟩).toFunctor.obj x).down.as) hevBase₁
      change f₁ ≫ (∏ᶜ fun _ : Fin 0 => Y₁).hom =
        ((br₁.left.app ⟨op W⟩).toFunctor.obj _).down.as at h1
      rw [hbr₁_id] at h1
      exact h1
    have hfB₂ : f₂ ≫ (∏ᶜ fun _ : Fin 0 => Y₂).hom =
        (((StackOver.twoFibreProductSnd _ a.classifying).left.app ⟨op W⟩).toFunctor.obj x).down.as := by
      have h2 := congrArg (fun F => ((F.app ⟨op W⟩).toFunctor.obj x).down.as) hevBase₂
      change f₂ ≫ (∏ᶜ fun _ : Fin 0 => Y₂).hom =
        ((br₂.left.app ⟨op W⟩).toFunctor.obj _).down.as at h2
      rw [hbr₂_id] at h2
      exact h2
    have hcompB : (f₁ ≫ ψP.left) ≫ (∏ᶜ fun _ : Fin 0 => Y₂).hom =
        f₂ ≫ (∏ᶜ fun _ : Fin 0 => Y₂).hom := by
      rw [Category.assoc, show ψP.left ≫ (∏ᶜ fun _ : Fin 0 => Y₂).hom =
          (∏ᶜ fun _ : Fin 0 => Y₁).hom from Over.w (Limits.Pi.map fun _ : Fin 0 => α.hom ≫ φ.hom),
        hfB₁, hfB₂]
    let m₁ : Over.mk (f₂ ≫ (∏ᶜ fun _ : Fin 0 => Y₂).hom) ⟶ (∏ᶜ fun _ : Fin 0 => Y₂) :=
      Over.homMk (f₁ ≫ ψP.left) hcompB
    let m₂ : Over.mk (f₂ ≫ (∏ᶜ fun _ : Fin 0 => Y₂).hom) ⟶ (∏ᶜ fun _ : Fin 0 => Y₂) :=
      Over.homMk f₂ rfl
    have hm : m₁ = m₂ := Limits.Pi.hom_ext _ _ fun i => Fin.elim0 i
    exact congrArg (fun g => ULift.up (Discrete.mk g)) (congrArg CommaMorphism.left hm)
  · let i₀ : Fin n := ⟨0, hn⟩
    let P₁ := (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁)
    let πP : P₁ ⟶ (Over.map B.hom).obj Y₁ := (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y₁) i₀)
    let ΔP : (Over.map B.hom).obj Y₁ ⟶ P₁ :=
      (Over.map B.hom).map (Pi.lift fun _ : Fin n => 𝟙 Y₁)
    have hret : ΔP ≫ πP = 𝟙 ((Over.map B.hom).obj Y₁) := by
      dsimp [ΔP, πP]
      rw [← CategoryTheory.Functor.map_comp, Limits.Pi.lift_comp_π (fun _ : Fin n => 𝟙 Y₁) i₀,
        CategoryTheory.Functor.map_id]
    obtain ⟨c, hyr_eq⟩ := mixedAssociatedBundleQuotientChart_yr_eq_of_retract X T ρ a Y₁ Y₂
      cover₁ cover₂ rep₁ rep₂ yr₁ yr₂ hAss₁ hAss₂ hChart₁ hChart₂ hyr₁ P₁ πP ΔP hret
    refine ⟨c, fun W x => ?_⟩
    let α := (associatedBundle_smul_aut hAss₁ c).choose
    let ψP := (Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => α.hom ≫ φ.hom)
    let f₁ : W ⟶ (∏ᶜ fun _ : Fin n => Y₁).left := ((ev₁.left.app ⟨op W⟩).toFunctor.obj x).down.as
    let f₂ : W ⟶ (∏ᶜ fun _ : Fin n => Y₂).left := ((ev₂.left.app ⟨op W⟩).toFunctor.obj x).down.as
    have hfB₁ : f₁ ≫ (∏ᶜ fun _ : Fin n => Y₁).hom =
        (((StackOver.twoFibreProductSnd _ a.classifying).left.app ⟨op W⟩).toFunctor.obj x).down.as := by
      have h1 := congrArg (fun F => ((F.app ⟨op W⟩).toFunctor.obj x).down.as) hevBase₁
      change f₁ ≫ (∏ᶜ fun _ : Fin n => Y₁).hom =
        ((br₁.left.app ⟨op W⟩).toFunctor.obj _).down.as at h1
      rw [hbr₁_id] at h1
      exact h1
    have hfB₂ : f₂ ≫ (∏ᶜ fun _ : Fin n => Y₂).hom =
        (((StackOver.twoFibreProductSnd _ a.classifying).left.app ⟨op W⟩).toFunctor.obj x).down.as := by
      have h2 := congrArg (fun F => ((F.app ⟨op W⟩).toFunctor.obj x).down.as) hevBase₂
      change f₂ ≫ (∏ᶜ fun _ : Fin n => Y₂).hom =
        ((br₂.left.app ⟨op W⟩).toFunctor.obj _).down.as at h2
      rw [hbr₂_id] at h2
      exact h2
    have hcompB : (f₁ ≫ ψP.left) ≫ (∏ᶜ fun _ : Fin n => Y₂).hom =
        f₂ ≫ (∏ᶜ fun _ : Fin n => Y₂).hom := by
      rw [Category.assoc, show ψP.left ≫ (∏ᶜ fun _ : Fin n => Y₂).hom =
          (∏ᶜ fun _ : Fin n => Y₁).hom from Over.w (Limits.Pi.map fun _ : Fin n => α.hom ≫ φ.hom),
        hfB₁, hfB₂]
    let m₁ : Over.mk (f₂ ≫ (∏ᶜ fun _ : Fin n => Y₂).hom) ⟶ (∏ᶜ fun _ : Fin n => Y₂) :=
      Over.homMk (f₁ ≫ ψP.left) hcompB
    let m₂ : Over.mk (f₂ ≫ (∏ᶜ fun _ : Fin n => Y₂).hom) ⟶ (∏ᶜ fun _ : Fin n => Y₂) :=
      Over.homMk f₂ rfl
    have hm : m₁ = m₂ := by
      apply Limits.Pi.hom_ext
      intro i
      apply Over.OverMorphism.ext
      change (f₁ ≫ ψP.left) ≫ (Pi.π (fun _ : Fin n => Y₂) i).left =
        f₂ ≫ (Pi.π (fun _ : Fin n => Y₂) i).left
      have hπ : ψP.left ≫ (Pi.π (fun _ : Fin n => Y₂) i).left =
          (Pi.π (fun _ : Fin n => Y₁) i).left ≫ (α.hom ≫ φ.hom).left :=
        congrArg CommaMorphism.left (Limits.Pi.map_π (fun _ : Fin n => α.hom ≫ φ.hom) i)
      rw [Category.assoc, hπ, ← Category.assoc]
      have hm₁ := congrArg (fun F => ((F.app ⟨op W⟩).toFunctor.obj x).down.as) (hevMarks₁ i)
      have hm₂ := congrArg (fun F => ((F.app ⟨op W⟩).toFunctor.obj x).down.as) (hevMarks₂ i)
      change f₁ ≫ (Pi.π (fun _ : Fin n => Y₁) i).left =
        ((yr₁.left.app ⟨op W⟩).toFunctor.obj _).down.as at hm₁
      change f₂ ≫ (Pi.π (fun _ : Fin n => Y₂) i).left =
        ((yr₂.left.app ⟨op W⟩).toFunctor.obj _).down.as at hm₂
      rw [hm₁, hm₂]
      exact hyr_eq W _
    exact congrArg (fun g => ULift.up (Discrete.mk g)) (congrArg CommaMorphism.left hm)

end HodgeAtoms
