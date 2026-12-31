module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_unique
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_chart_smul
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack
open scoped MonObj Bicategory

attribute [local instance high] SubMulAction.mulAction

namespace HodgeAtoms

universe u

local notation "S" => Spec (CommRingCat.of ℂ)

/-- For a commutative group scheme `G` over `S`, any global section `c : 𝟙_ (Over S) ⟶ G` induces
a canonical fibrewise automorphism `α : Y ≅ Y` over `B` of any algebraic associated bundle
`(Y, cover)`, intertwining `cover` with `(u, x) ↦ (u, c • x)`. -/
theorem associatedBundle_smul_aut {S₀ : Scheme.{u}} {G U X B : Over S₀}
    [GrpObj G] [IsCommMonObj G] [ModObj G U] [ModObj G X]
    {π : U ⟶ B} [IsFppfGTorsor (G := G) π]
    {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (hY : IsAlgebraicAssociatedBundle γ[G, U] γ[G, X] π Y cover)
    (c : 𝟙_ (Over S₀) ⟶ G) :
    ∃! α : Y ≅ Y,
      cover ≫ (Over.map B.hom).map α.hom =
        lift (fst U X) (lift (toUnit (U ⊗ X) ≫ c) (snd U X) ≫ γ[G, X]) ≫ cover := by
  obtain ⟨hpb, hInv⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hY
  have mkMap : ∀ (c₀ : 𝟙_ (Over S₀) ⟶ G),
      ∃! φ : Y ⟶ Y, cover ≫ (Over.map B.hom).map φ =
        lift (fst U X) (lift (toUnit (U ⊗ X) ≫ c₀) (snd U X) ≫ γ[G, X]) ≫ cover := by
    intro c₀
    let g : U ⊗ X ⟶ (Over.map B.hom).obj Y :=
      lift (fst U X) (lift (toUnit (U ⊗ X) ≫ c₀) (snd U X) ≫ γ[G, X]) ≫ cover
    have hgB : g ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) = fst U X ≫ π := by
      dsimp [g]
      rw [Category.assoc, hpb.w, lift_fst_assoc]
    have hgInv :
        lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ γ[G, X]) ≫ g = snd G (U ⊗ X) ≫ g := by
      let h' : G ⊗ (U ⊗ X) ⟶ G := fst G (U ⊗ X)
      let u' : G ⊗ (U ⊗ X) ⟶ U := snd G (U ⊗ X) ≫ fst U X
      let x' : G ⊗ (U ⊗ X) ⟶ X := snd G (U ⊗ X) ≫ snd U X
      let c' : G ⊗ (U ⊗ X) ⟶ G := toUnit (G ⊗ (U ⊗ X)) ≫ c₀
      have h1 : G ◁ fst U X ≫ γ[G, U] = h' • u' := by
        change lift (fst G (U ⊗ X)) (snd G (U ⊗ X) ≫ fst U X) ≫ γ[G, U] = _
        rfl
      have h2 : G ◁ snd U X ≫ γ[G, X] = h' • x' := by
        change lift (fst G (U ⊗ X)) (snd G (U ⊗ X) ≫ snd U X) ≫ γ[G, X] = _
        rfl
      have hcomp : lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ γ[G, X]) ≫
          lift (fst U X) (lift (toUnit (U ⊗ X) ≫ c₀) (snd U X) ≫ γ[G, X]) =
          lift h' (lift u' (c' • x')) ≫
            lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ γ[G, X]) := by
        apply hom_ext
        · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← Category.assoc,
            lift_whiskerLeft, lift_fst]
          exact h1
        · simp only [lift_snd, Category.assoc]
          have htoU : lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ γ[G, X]) ≫
              toUnit (U ⊗ X) = toUnit (G ⊗ (U ⊗ X)) := toUnit_unique _ _
          have hL : lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ γ[G, X]) ≫
              lift (toUnit (U ⊗ X) ≫ c₀) (snd U X) ≫ γ[G, X] = c' • (h' • x') := by
            rw [← Category.assoc, comp_lift, ← Category.assoc, htoU, lift_snd, h2]
            rfl
          have hR : lift h' (lift u' (c' • x')) ≫ G ◁ snd U X ≫ γ[G, X] = h' • (c' • x') := by
            rw [← Category.assoc, lift_whiskerLeft, lift_snd]
            rfl
          rw [hL, hR, ← mul_smul, ← mul_smul, mul_comm]
      calc lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ γ[G, X]) ≫ g
          = (lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ γ[G, X]) ≫
              lift (fst U X) (lift (toUnit (U ⊗ X) ≫ c₀) (snd U X) ≫ γ[G, X])) ≫ cover := by
                dsimp [g]; rw [Category.assoc]
        _ = lift h' (lift u' (c' • x')) ≫
              (lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ γ[G, X]) ≫ cover) := by
                rw [hcomp, Category.assoc]
        _ = lift h' (lift u' (c' • x')) ≫ snd G (U ⊗ X) ≫ cover := by rw [hInv]
        _ = lift u' (c' • x') ≫ cover := by rw [← Category.assoc, lift_snd]
        _ = snd G (U ⊗ X) ≫ g := by
              dsimp [g, u', x', c']
              rw [← Category.assoc]
              congr 1
              apply hom_ext
              · simp
              · simp only [lift_snd, Category.assoc]
                rw [← Category.assoc, comp_lift, ← Category.assoc,
                  toUnit_unique (snd G (U ⊗ X) ≫ toUnit (U ⊗ X)) (toUnit (G ⊗ (U ⊗ X)))]
                rfl
    exact isAlgebraicAssociatedBundle_existsUnique_hom hY g hgB hgInv
  obtain ⟨f, hf, hf_uniq⟩ := mkMap c
  obtain ⟨g, hg, _⟩ := mkMap c⁻¹
  have hcomp_id : ∀ (a b : 𝟙_ (Over S₀) ⟶ G) (φ ψ : Y ⟶ Y),
      cover ≫ (Over.map B.hom).map φ =
        lift (fst U X) (lift (toUnit (U ⊗ X) ≫ a) (snd U X) ≫ γ[G, X]) ≫ cover →
      cover ≫ (Over.map B.hom).map ψ =
        lift (fst U X) (lift (toUnit (U ⊗ X) ≫ b) (snd U X) ≫ γ[G, X]) ≫ cover →
      b * a = 1 → φ ≫ ψ = 𝟙 Y := by
    intro a b φ ψ hφ hψ hba
    obtain ⟨u, _, hu_uniq⟩ := isAlgebraicAssociatedBundle_existsUnique_hom hY cover hpb.w hInv
    have h1 : cover ≫ (Over.map B.hom).map (φ ≫ ψ) = cover := by
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hφ, Category.assoc, hψ,
        ← Category.assoc]
      have hba' : lift (fst U X) (lift (toUnit (U ⊗ X) ≫ a) (snd U X) ≫ γ[G, X]) ≫
          lift (fst U X) (lift (toUnit (U ⊗ X) ≫ b) (snd U X) ≫ γ[G, X]) = 𝟙 (U ⊗ X) := by
        apply hom_ext
        · simp
        · simp only [Category.assoc, lift_snd, Category.id_comp]
          have hL : lift (fst U X) (lift (toUnit (U ⊗ X) ≫ a) (snd U X) ≫ γ[G, X]) ≫
              lift (toUnit (U ⊗ X) ≫ b) (snd U X) ≫ γ[G, X] =
              (toUnit (U ⊗ X) ≫ b) • ((toUnit (U ⊗ X) ≫ a) • snd U X) := by
            rw [← Category.assoc, comp_lift, ← Category.assoc,
              toUnit_unique (lift (fst U X) (lift (toUnit (U ⊗ X) ≫ a) (snd U X) ≫ γ[G, X]) ≫
                toUnit (U ⊗ X)) (toUnit (U ⊗ X)), lift_snd]
            rfl
          rw [hL, ← mul_smul]
          have hmul : (toUnit (U ⊗ X) ≫ b) * (toUnit (U ⊗ X) ≫ a) = 1 := by
            have hcomp_mul : (toUnit (U ⊗ X) ≫ b) * (toUnit (U ⊗ X) ≫ a) =
                toUnit (U ⊗ X) ≫ (b * a) := by
              change lift (toUnit (U ⊗ X) ≫ b) (toUnit (U ⊗ X) ≫ a) ≫ μ[G] =
                toUnit (U ⊗ X) ≫ lift b a ≫ μ[G]
              rw [← Category.assoc, comp_lift]
            rw [hcomp_mul, hba]
            change toUnit (U ⊗ X) ≫ toUnit (𝟙_ (Over S₀)) ≫ η[G] = toUnit (U ⊗ X) ≫ η[G]
            rw [← Category.assoc,
              toUnit_unique (toUnit (U ⊗ X) ≫ toUnit (𝟙_ (Over S₀))) (toUnit (U ⊗ X))]
          rw [hmul, one_smul]
      rw [hba', Category.id_comp]
    have h2 : cover ≫ (Over.map B.hom).map (𝟙 Y) = cover := by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (hu_uniq (φ ≫ ψ) h1).trans (hu_uniq (𝟙 Y) h2).symm
  have hfg : f ≫ g = 𝟙 Y := hcomp_id c c⁻¹ f g hf hg (inv_mul_cancel c)
  have hgf : g ≫ f = 𝟙 Y := hcomp_id c⁻¹ c g f hg hf (mul_inv_cancel c)
  refine ⟨⟨f, g, hfg, hgf⟩, hf, fun α hα => Iso.ext (hf_uniq α.hom hα)⟩

/-- On complex points, composing the unique associated-bundle comparison `φ : Y₁ ⟶ Y₂` with a
fibrewise scalar twist `α : Y₁ ⟶ Y₁` induces `borelApproximationPerm σ ∘ borelApproximationSmul c`
between the Borel bundle charts `eY₁` and `eY₂`. -/
theorem borelAssociatedBundleChart_eY_comp_smul {s : ℕ} {G U X B : Over S}
    [GrpObj G] [ModObj G X] [MulAction ℂˣ (ComplexPoint X)] [ContinuousSMul ℂˣ (ComplexPoint X)]
    {Y₁ Y₂ : Over B.left} {π : U ⟶ B}
    {cover₁ : U ⊗ X ⟶ (Over.map B.hom).obj Y₁}
    {cover₂ : U ⊗ X ⟶ (Over.map B.hom).obj Y₂}
    {coordinates₁ coordinates₂ : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {eB₁ eB₂ : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY₁ : ComplexPoint ((Over.map B.hom).obj Y₁) ≃ₜ borelApproximation (ComplexPoint X) s}
    {eY₂ : ComplexPoint ((Over.map B.hom).obj Y₂) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h₁ : BorelAssociatedBundleChart s U X B Y₁ π cover₁ coordinates₁ eB₁ eY₁)
    (h₂ : BorelAssociatedBundleChart s U X B Y₂ π cover₂ coordinates₂ eB₂ eY₂)
    (α : Y₁ ⟶ Y₁) (φ : Y₁ ⟶ Y₂) (c : 𝟙_ (Over S) ⟶ G) (c' : ℂˣ)
    (hc : ∀ x : ComplexPoint X, c' • x = lift c x ≫ γ[G, X])
    (hα : cover₁ ≫ (Over.map B.hom).map α =
      lift (fst U X) (lift (toUnit (U ⊗ X) ≫ c) (snd U X) ≫ γ[G, X]) ≫ cover₁)
    (hφ : cover₁ ≫ (Over.map B.hom).map φ = cover₂)
    (σ : Equiv.Perm (Fin (s + 1)))
    (hσ : ∀ (u : ComplexPoint U) (j : Fin (s + 1)),
      (coordinates₂ u).val j = (coordinates₁ u).val (σ j))
    (y : ComplexPoint ((Over.map B.hom).obj Y₁)) :
    eY₂ (Point.map ((Over.map B.hom).map (α ≫ φ)) y) =
      borelApproximationPerm (ComplexPoint X) s σ
        (borelApproximationSmul (ComplexPoint X) s c' (eY₁ y)) := by
  obtain ⟨u, x, rfl⟩ := BorelAssociatedBundleChart.cover_surjective h₁ y
  have h1 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h₁).2 u
  have h2 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h₂).2 u
  have hmap : Point.map ((Over.map B.hom).map (α ≫ φ)) (Point.map cover₁ (lift u x)) =
      Point.map cover₂ (lift u (c' • x)) := by
    rw [← Point.map_comp_apply cover₁, CategoryTheory.Functor.map_comp, ← Category.assoc, hα,
      Category.assoc, hφ, Point.map_comp_apply]
    congr 1
    change lift u x ≫ lift (fst U X) (lift (toUnit (U ⊗ X) ≫ c) (snd U X) ≫ γ[G, X]) =
      lift u (c' • x)
    rw [comp_lift, lift_fst, ← Category.assoc, comp_lift, ← Category.assoc,
      toUnit_unique (lift u x ≫ toUnit (U ⊗ X)) (𝟙 (𝟙_ (Over S))), lift_snd]
    congr 1
    exact (congrArg (fun k => lift k x ≫ γ[G, X]) (Category.id_comp c)).trans (hc x).symm
  rw [hmap, h2.2 (c' • x), h1.2 x, borelApproximationSmul_mk, borelApproximationPerm_mk]
  congr 1
  exact Subtype.ext (funext fun j => hσ u j)

namespace Stack

/-- Evaluating an equivariant map to a represented scheme-action stack at a translated section
`m • s₁ = s₂` multiplies the resulting point of `X` by `m ≫ ρ.hom.hom`. -/
theorem coherentEquivariantMap_at_smul_schemeAction {R : Type u} [CommRing R]
    (T : Grp (Over (Spec (CommRingCat.of R)))) [IsAffineHom T.X.hom] [Flat T.X.hom]
    [LocallyOfFinitePresentation T.X.hom] (X : Over (Spec (CommRingCat.of R))) [ModObj T.X X]
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r)) ⟶ T)
    (Q : Mod (Over (Spec (CommRingCat.of R)))
      (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X)
    (U : Over (Spec (CommRingCat.of R))) (s₁ s₂ : U ⟶ Q.X)
    (m : U ⟶ (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X) (hm : m • s₁ = s₂)
    (rep : (schemeActionEquivariantChowStack T X ρ).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X))
    (w : CoherentEquivariantMaps (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r)))
      (schemeActionEquivariantChowStack T X ρ).action Q) :
    let G := TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))
    let A := (schemeActionEquivariantChowStack T X ρ).action
    let h := congrArg (fun (K : LocallyDiscrete (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ᵖ
        Cat.{u, u + 1}) => K.obj ⟨op U⟩) rep
    let f₁ : U ⟶ X := ((eqToHom h).toFunctor.obj (coherentEquivariantMap_at G A Q U s₁ w)).down.as
    let f₂ : U ⟶ X := ((eqToHom h).toFunctor.obj (coherentEquivariantMap_at G A Q U s₂ w)).down.as
    f₂ = (m ≫ ρ.hom.hom) • f₁ := by
  let S₀ := Spec (CommRingCat.of R)
  let G := TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))
  have gen : ∀ (F : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
      (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
      (hF : F = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X))
      (hA : A.action = (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
        (schemeActionPoints T X ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
      (w : CoherentEquivariantMaps G A Q),
      let h := congrArg (fun (K : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) =>
        K.obj ⟨op U⟩) hF
      let f₁ : U ⟶ X := ((eqToHom h).toFunctor.obj (coherentEquivariantMap_at G A Q U s₁ w)).down.as
      let f₂ : U ⟶ X := ((eqToHom h).toFunctor.obj (coherentEquivariantMap_at G A Q U s₂ w)).down.as
      f₂ = (m ≫ ρ.hom.hom) • f₁ := by
    intro F A hF hA w
    rcases A with ⟨act, hres⟩
    subst hF
    subst hA
    let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
    let p₁ : SchemeActionLabels G Q := ⟨b, ⟨⟨s₁⟩⟩⟩
    let p₂ : SchemeActionLabels G Q := ⟨b, ⟨⟨s₂⟩⟩⟩
    let α : b ⟶ b := Grothendieck.Hom.mk (𝟙 (op U)) m
    let β : p₁ ⟶ p₂ :=
      Grothendieck.Hom.mk α (Discrete.eqToHom (by
        change m • (𝟙 U ≫ s₁) = s₂
        rw [Category.id_comp, hm]))
    let k := w.val.map β
    have e₁ : (w.val.obj p₁).base = b := CategoryTheory.Functor.congr_obj w.property p₁
    have e₂ : (w.val.obj p₂).base = b := CategoryTheory.Functor.congr_obj w.property p₂
    have hkbase : k.base = eqToHom e₁ ≫ α ≫ eqToHom e₂.symm :=
      CategoryTheory.Functor.congr_hom w.property β
    have step : ∀ (x₁ x₂ : Pseudofunctor.Grothendieck
        ((Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
          (schemeActionPoints T X ⋙ discreteCat.{u, u + 1}).toPseudofunctor'))
        (e₁ : x₁.base = b) (e₂ : x₂.base = b) (k : x₁ ⟶ x₂)
        (_ : k.base = eqToHom e₁ ≫ α ≫ eqToHom e₂.symm),
        let h₁ := congrArg (fun a => ((Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
          (schemeActionPoints T X ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨a⟩) e₁
        let h₂ := congrArg (fun a => ((Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp
          (schemeActionPoints T X ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨a⟩) e₂
        let hr := congrArg (fun (K : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) =>
          K.obj ⟨op U⟩) hres
        let g₁ : U ⟶ X := ((eqToHom (h₁.trans hr)).toFunctor.obj x₁.fiber).down.as
        let g₂ : U ⟶ X := ((eqToHom (h₂.trans hr)).toFunctor.obj x₂.fiber).down.as
        g₂ = (m ≫ ρ.hom.hom) • g₁ := by
      intro x₁ x₂ e₁ e₂ k hk
      rcases x₁ with ⟨b₁, f₁⟩
      rcases x₂ with ⟨b₂, f₂⟩
      dsimp only at e₁ e₂ hk
      subst e₁
      subst e₂
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hk
      let f₁' : U ⟶ X := f₁.down.as
      let f₂' : U ⟶ X := f₂.down.as
      have heq : (m ≫ ρ.hom.hom) • (𝟙 U ≫ f₁') = f₂' := by
        rcases k with ⟨kb, kf⟩
        dsimp only at hk
        subst hk
        have hkf := kf.eq
        change (((schemeActionPoints T X ⋙ discreteCat.{u, u + 1}).toPseudofunctor'.map
            ((Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
              (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.map
              α.toLoc)).toFunctor.obj f₁).down.as = f₂.down.as at hkf
        rw [CategoryTheory.Functor.toPseudofunctor_map] at hkf
        dsimp only [Quiver.Hom.toLoc] at hkf
        change ((schemeActionPoints T X).map
            ((Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
              (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map α)) f₁' = f₂' at hkf
        have hfib : (show U ⟶ T.X from
            ((Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
              (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map α).fiber) = m ≫ ρ.hom.hom := by
          have heq1 : ∀ (X₁ Y₁ : SingleObj (U ⟶ T.X)) (e : X₁ = Y₁),
              (eqToHom e : X₁ ⟶ Y₁) = (1 : U ⟶ T.X) := fun _ _ e => by subst e; rfl
          erw [Grothendieck.map_map_fiber, SingleObj.comp_as_mul, heq1]
          change ((GrpCat.Hom.hom ((yonedaGrp.map ρ).app (op U))) m : U ⟶ T.X) * 1 = m ≫ ρ.hom.hom
          rw [mul_one, yonedaGrp_map_app]
          rfl
        change (show U ⟶ T.X from
            ((Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
              (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map α).fiber) • (𝟙 U ≫ f₁') = f₂' at hkf
        rw [hfib] at hkf
        exact hkf
      rw [Category.id_comp] at heq
      exact heq.symm
    exact step (w.val.obj p₁) (w.val.obj p₂) e₁ e₂ k hkbase
  exact gen _ _ rep (schemeActionEquivariantChowStack_action_action T X ρ) w

end Stack

end HodgeAtoms
