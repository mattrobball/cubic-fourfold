module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_rho
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart.api
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_action
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_section
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import Mathlib.AlgebraicGeometry.Morphisms.Flat

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

/-- Descent of a `G`-equivariant pair `(uX, fX) : P ⟶ U ⊗ X` along a `G`-torsor `π_P : P ⟶ B_P`
through a `G`-invariant associated-bundle cover `cover : U ⊗ X ⟶ YOver`. -/
private theorem existsUnique_descend_associated {S₀ : Scheme.{0}} (G : Grp (Over S₀))
    {U X YOver P B_P : Over S₀}
    [ModObj G.X U] [ModObj G.X X] [ModObj G.X P]
    (π_P : P ⟶ B_P) [IsFppfGTorsor (G := G.X) π_P]
    (cover : U ⊗ X ⟶ YOver)
    (hAssInv :
      lift (G.X ◁ fst U X ≫ γ[G.X, U]) (G.X ◁ snd U X ≫ γ[G.X, X]) ≫ cover =
        snd G.X (U ⊗ X) ≫ cover)
    (uX : P ⟶ U) [IsModHom G.X uX]
    (fX : P ⟶ X) [IsModHom G.X fX] :
    ∃! φ : B_P ⟶ YOver, π_P ≫ φ = lift uX fX ≫ cover := by
  apply IsFppfGTorsor.existsUnique_descend (G := G.X) π_P (lift uX fX ≫ cover)
  have hdiag : γ[G.X, P] ≫ lift uX fX =
      lift (fst G.X P) (snd G.X P ≫ lift uX fX) ≫
        lift (G.X ◁ fst U X ≫ γ[G.X, U]) (G.X ◁ snd U X ≫ γ[G.X, X]) := by
    apply hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← Category.assoc,
        lift_whiskerLeft, Category.assoc, lift_fst]
      have hw : lift (fst G.X P) (snd G.X P ≫ uX) = G.X ◁ uX := by
        apply hom_ext <;> simp
      rw [hw]
      exact IsModHom.smul_hom (A := G.X) (f := uX)
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← Category.assoc,
        lift_whiskerLeft, Category.assoc, lift_snd]
      have hw : lift (fst G.X P) (snd G.X P ≫ fX) = G.X ◁ fX := by
        apply hom_ext <;> simp
      rw [hw]
      exact IsModHom.smul_hom (A := G.X) (f := fX)
  rw [← Category.assoc, hdiag, Category.assoc, hAssInv, ← Category.assoc, lift_snd, Category.assoc]

/-- Existence of a strong transformation into a represented scheme stack realizing an invariant
and pullback-compatible object map `objFun`. -/
private theorem exists_strongTransToSchemeStack {F : SchPseudofunctor.{0}} {Z : Scheme.{0}}
    (objFun : ∀ (T : Scheme.{0}), F.obj ⟨op T⟩ → (T ⟶ Z))
    (map_eq : ∀ {T : Scheme.{0}} {x y : F.obj ⟨op T⟩}, (x ⟶ y) → objFun T x = objFun T y)
    (pull_eq : ∀ {T' T : Scheme.{0}} (f : T' ⟶ T) (x : F.obj ⟨op T⟩),
      objFun T' ((F.map f.op.toLoc).toFunctor.obj x) = f ≫ objFun T x) :
    ∃ τ : F ⟶ (schemeStack Z).toSchPseudofunctor,
      ∀ (T : Scheme.{0}) (x : F.obj ⟨op T⟩),
        ((τ.app ⟨op T⟩).toFunctor.obj x).down.as = objFun T x := by
  let τ : F ⟶ (schemeStack Z).toSchPseudofunctor :=
    { app := fun U =>
        Cat.Hom.ofFunctor
          { obj := fun x => (⟨⟨objFun U.as.unop x⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj U)
            map := fun α => homOfEq (yoneda.obj Z) (map_eq α)
            map_id := fun x =>
              Subsingleton.elim
                (α := Discrete.mk (objFun U.as.unop x) ⟶ Discrete.mk (objFun U.as.unop x)) _ _
            map_comp := fun {x y z} _ _ =>
              Subsingleton.elim
                (α := Discrete.mk (objFun U.as.unop x) ⟶ Discrete.mk (objFun U.as.unop z)) _ _ }
      naturality := fun {U V} f =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun x =>
            { hom := homOfEq (yoneda.obj Z) (pull_eq f.as.unop x)
              inv := homOfEq (yoneda.obj Z) (pull_eq f.as.unop x).symm
              hom_inv_id := Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _
              inv_hom_id := Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _ })
          (fun _ => Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _))
      naturality_naturality := fun {_ _} _ _ _ => by
        apply Cat.Hom₂.ext; ext x
        exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _
      naturality_id := fun _ => by
        apply Cat.Hom₂.ext; ext x
        exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _
      naturality_comp := fun _ _ => by
        apply Cat.Hom₂.ext; ext x
        exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _ }
  exact ⟨τ, fun _ _ => rfl⟩

/-- Abstract descent of an associated-bundle morphism from a pseudofunctor `F` equipped with a
torsor functor `R`, test-scheme marking `χMixed`, constant torsor morphism `ρChart`, and natural
family of equivariant maps `fMod`. -/
private theorem exists_mixedChartYr_gen {S₀ : Scheme.{0}} (G : Grp (Over S₀))
    [IsAffineHom G.X.hom]
    (t : (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (X : Over S₀) [ModObj G.X X]
    (Y : Over t.base.left)
    (cover : t.fiber.E ⊗ X ⟶ (Over.map t.base.hom).obj Y)
    (hAssPb : IsPullback cover (fst t.fiber.E X)
      (Over.homMk Y.hom rfl : (Over.map t.base.hom).obj Y ⟶ t.base) t.fiber.π)
    (hAssInv :
      letI := t.fiber.act
      lift (G.X ◁ fst t.fiber.E X ≫ γ[G.X, t.fiber.E])
        (G.X ◁ snd t.fiber.E X ≫ γ[G.X, X]) ≫ cover =
        snd G.X (t.fiber.E ⊗ X) ≫ cover)
    (F : SchPseudofunctor.{0})
    (R : F.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (χMixed : R ⋙ totalProj (quotientSlice G.X (Over.mk (𝟙 S₀))) ≅
      Pseudofunctor.CoGrothendieck.forget F)
    (ρChart : R ⟶ (Functor.const F.CoGrothendieck).obj t)
    (sndMap : ∀ x : F.CoGrothendieck, x.base ⟶ t.base.left)
    (hρ_base_left : ∀ x, (ρChart.app x).base.left = χMixed.hom.app x ≫ sndMap x)
    (fMod : ∀ x : F.CoGrothendieck,
      (torsorTotalSpace G).obj (R.obj x) ⟶ ({ X := X, mod := inferInstance } : Mod (Over S₀) G.X))
    (hfMod_nat : ∀ {x₁ x₂ : F.CoGrothendieck} (m : x₁ ⟶ x₂),
      ((torsorTotalSpace G).map (R.map m)).hom ≫ (fMod x₂).hom = (fMod x₁).hom) :
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
    let YOver : Over S₀ := (Over.map t.base.hom).obj Y
    ∃ (yrLeft : F ⟶ (schemeStack Y.left).toSchPseudofunctor)
      (φDesc : ∀ x : F.CoGrothendieck, (R.obj x).base ⟶ YOver),
      (∀ x, (R.obj x).fiber.π ≫ φDesc x = lift (E.map (ρChart.app x)) (fMod x).hom ≫ cover) ∧
      (∀ (V : Scheme.{0}) (y : F.obj ⟨op V⟩),
        ((yrLeft.app ⟨op V⟩).toFunctor.obj y).down.as =
          χMixed.inv.app ⟨V, y⟩ ≫ (φDesc ⟨V, y⟩).left) ∧
      (∀ (V : Scheme.{0}) (y : F.obj ⟨op V⟩),
        ((yrLeft.app ⟨op V⟩).toFunctor.obj y).down.as ≫ Y.hom = sndMap ⟨V, y⟩) := by
  intro E YOver
  let : ModObj G.X t.fiber.E := t.fiber.act
  let YtoB : YOver ⟶ t.base := Over.homMk Y.hom rfl
  have hdesc : ∀ x : F.CoGrothendieck,
      ∃! φ : (R.obj x).base ⟶ YOver,
        (R.obj x).fiber.π ≫ φ = lift (E.map (ρChart.app x)) (fMod x).hom ≫ cover := by
    intro x
    let rObj := R.obj x
    let uX : rObj.fiber.E ⟶ t.fiber.E := E.map (ρChart.app x)
    let fX : rObj.fiber.E ⟶ X := (fMod x).hom
    exact @existsUnique_descend_associated _ G t.fiber.E X YOver rObj.fiber.E rObj.base
      t.fiber.act _ rObj.fiber.act rObj.fiber.π rObj.fiber.isTorsor cover hAssInv
      uX ((torsorTotalSpace G).map (ρChart.app x)).isModHom fX (fMod x).isModHom
  let φDesc : ∀ x : F.CoGrothendieck, (R.obj x).base ⟶ YOver :=
    fun x => Classical.choose (hdesc x)
  have hφDesc : ∀ x, (R.obj x).fiber.π ≫ φDesc x =
      lift (E.map (ρChart.app x)) (fMod x).hom ≫ cover :=
    fun x => (Classical.choose_spec (hdesc x)).1
  have hφDesc_nat : ∀ {x₁ x₂ : F.CoGrothendieck} (m : x₁ ⟶ x₂),
      (R.map m).base ≫ φDesc x₂ = φDesc x₁ := by
    intro x₁ x₂ m
    let r₁ := R.obj x₁
    have : Flat r₁.fiber.π.left := r₁.fiber.isTorsor.isFlat
    have : Surjective r₁.fiber.π.left := r₁.fiber.isTorsor.isSurjective
    have : Epi r₁.fiber.π.left := Flat.epi_of_flat_of_surjective r₁.fiber.π.left
    apply Over.OverMorphism.ext
    apply (cancel_epi r₁.fiber.π.left).mp
    change (r₁.fiber.π ≫ (R.map m).base ≫ φDesc x₂).left = (r₁.fiber.π ≫ φDesc x₁).left
    congr 1
    have hπnat : E.map (R.map m) ≫ (R.obj x₂).fiber.π = r₁.fiber.π ≫ (R.map m).base :=
      (torsorTotalSpaceCartesianSquare G (R.map m)).w
    have hρnat : E.map (R.map m) ≫ E.map (ρChart.app x₂) = E.map (ρChart.app x₁) := by
      rw [← Functor.map_comp]
      exact congrArg E.map ((ρChart.naturality m).trans (Category.comp_id _))
    have h1 : r₁.fiber.π ≫ (R.map m).base ≫ φDesc x₂ =
        E.map (R.map m) ≫ lift (E.map (ρChart.app x₂)) (fMod x₂).hom ≫ cover :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ φDesc x₂) hπnat.symm).trans
          ((Category.assoc _ _ _).trans
            (congrArg (E.map (R.map m) ≫ ·) (hφDesc x₂))))
    have h2 : E.map (R.map m) ≫ lift (E.map (ρChart.app x₂)) (fMod x₂).hom ≫ cover =
        lift (E.map (ρChart.app x₁)) (fMod x₁).hom ≫ cover :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ cover) (comp_lift _ _ _)).trans
          (congrArg (· ≫ cover) (congrArg₂ lift hρnat (hfMod_nat m))))
    exact h1.trans (h2.trans (hφDesc x₁).symm)
  let objFun : ∀ (V : Scheme.{0}), F.obj ⟨op V⟩ → (V ⟶ Y.left) :=
    fun V y => χMixed.inv.app ⟨V, y⟩ ≫ (φDesc ⟨V, y⟩).left
  have hobjFun_nat : ∀ {x₁ x₂ : F.CoGrothendieck} (m : x₁ ⟶ x₂),
      m.base ≫ objFun x₂.base x₂.fiber = objFun x₁.base x₁.fiber := by
    intro x₁ x₂ m
    have hχnat : m.base ≫ χMixed.inv.app x₂ = χMixed.inv.app x₁ ≫ (R.map m).base.left :=
      χMixed.inv.naturality m
    have hφL : (R.map m).base.left ≫ (φDesc x₂).left = (φDesc x₁).left :=
      (Over.comp_left _ _).symm.trans (congrArg CommaMorphism.left (hφDesc_nat m))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (φDesc x₂).left) hχnat).trans
        ((Category.assoc _ _ _).trans (congrArg (χMixed.inv.app x₁ ≫ ·) hφL)))
  obtain ⟨yrLeft, hyrLeft_app⟩ := exists_strongTransToSchemeStack objFun
    (fun {V y₁ y₂} α => by
      have h := hobjFun_nat (⟨𝟙 V, α ≫ (F.mapId ⟨op V⟩).inv.toNatTrans.app y₂⟩ :
        (⟨V, y₁⟩ : F.CoGrothendieck) ⟶ ⟨V, y₂⟩)
      exact (Category.id_comp _).symm.trans h |>.symm)
    (fun {V' V} f y =>
      (hobjFun_nat (⟨f, 𝟙 _⟩ :
        (⟨V', (F.map f.op.toLoc).toFunctor.obj y⟩ : F.CoGrothendieck) ⟶ ⟨V, y⟩)).symm)
  have hφDesc_toB : ∀ x, φDesc x ≫ YtoB = (ρChart.app x).base := by
    intro x
    let rObj := R.obj x
    have : Flat rObj.fiber.π.left := rObj.fiber.isTorsor.isFlat
    have : Surjective rObj.fiber.π.left := rObj.fiber.isTorsor.isSurjective
    have : Epi rObj.fiber.π.left := Flat.epi_of_flat_of_surjective rObj.fiber.π.left
    apply Over.OverMorphism.ext
    apply (cancel_epi rObj.fiber.π.left).mp
    change (rObj.fiber.π ≫ φDesc x ≫ YtoB).left = (rObj.fiber.π ≫ (ρChart.app x).base).left
    congr 1
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ YtoB) (hφDesc x)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (lift (E.map (ρChart.app x)) (fMod x).hom ≫ ·) hAssPb.w).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ t.fiber.π) (lift_fst _ _)).trans
                (torsorTotalSpaceCartesianSquare G (ρChart.app x)).w)))))
  have hobjFun_Yhom : ∀ (V : Scheme.{0}) (y : F.obj ⟨op V⟩),
      objFun V y ≫ Y.hom = sndMap ⟨V, y⟩ := by
    intro V y
    have h1 : (φDesc ⟨V, y⟩).left ≫ Y.hom = (ρChart.app ⟨V, y⟩).base.left :=
      congrArg CommaMorphism.left (hφDesc_toB ⟨V, y⟩)
    have hinv : χMixed.inv.app ⟨V, y⟩ ≫ χMixed.hom.app ⟨V, y⟩ = 𝟙 V :=
      congrArg (fun τ => τ.app ⟨V, y⟩) χMixed.inv_hom_id
    exact (Category.assoc _ _ _).trans
      ((congrArg (χMixed.inv.app ⟨V, y⟩ ≫ ·) (h1.trans (hρ_base_left ⟨V, y⟩))).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ sndMap ⟨V, y⟩) hinv).trans (Category.id_comp _))))
  exact ⟨yrLeft, φDesc, hφDesc, hyrLeft_app,
    fun V y => (congrArg (· ≫ Y.hom) (hyrLeft_app V y)).trans (hobjFun_Yhom V y)⟩

attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget
  schemeActionEquivariantChowStack

variable {k : Type} [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Build `yr : a.mixed q ⟶ Rep YOver` from `mixedChartRho`, together with its
`MixedAssociatedBundleQuotientChart` witness, base compatibility, and objectwise descent equation. -/
theorem exists_mixedChartYr_core
    (X : Over S) (T : Grp (Over S))
    [ModObj T.X X] [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : GTor(r) ⟶ T)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (rep : (schemeActionEquivariantChowStack T X ρ).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X))
    (hAss :
      letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X) ≫ ModObj.smul (M := T.X) (X := X))
        a.pair.torsorObject.π Y cover) :
    let G := GTor(r)
    letI : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
    let Z := schemeActionEquivariantChowStack T X ρ
    let P := stackActionQuotientSlicePresentation G Z.stack Z.action
    let q := stackActionQuotientForget G Z.stack Z.action
    let B := a.pair.quotient
    let cF := map (a.toQuotient q).left
    let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let χMixed := Functor.isoWhiskerLeft cF (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val
    let Pmod : Mod (Over S) G.X := { X := X, mod := inferInstance }
    ∃ (mkEq : ∀ {Q : Mod (Over S) G.X}, (Q ⟶ Pmod) → CoherentEquivariantMaps G Z.action Q)
      (ev : ∀ {Q : Mod (Over S) G.X}, CoherentEquivariantMaps G Z.action Q → (Q ⟶ Pmod))
      (yr : StackOver.Hom (a.mixed q) (Rep ((Over.map B.hom).obj Y))),
      (∀ {Q} (m : Q ⟶ Pmod), ev (mkEq m) = m) ∧
      (∀ {Q} {f₁ f₂ : CoherentEquivariantMaps G Z.action Q}, (f₁ ⟶ f₂) → ev f₁ = ev f₂) ∧
      (∀ {Q} {f₁ f₂ : CoherentEquivariantMaps G Z.action Q}, ev f₁ = ev f₂ → f₁ = f₂) ∧
      (∀ {Q} {f₁ f₂ : CoherentEquivariantMaps G Z.action Q}, Subsingleton (f₁ ⟶ f₂)) ∧
      (∀ {Q₁ Q₂} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G Z.action Q₂),
        ev ((coherentEquivariantMapsPrecomp G Z.action m).obj f) = m ≫ ev f) ∧
      MixedAssociatedBundleQuotientChart a Z.stack Z.action X ((Over.map B.hom).obj Y) rep cover yr ∧
      (∀ (V : Scheme.{0}) (y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩),
        ((yr.left.app ⟨op V⟩).toFunctor.obj y).down.as ≫ Y.hom = y.snd.down.as) ∧
      ∀ x : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck,
        ∃ φ : (R.obj x).base ⟶ (Over.map B.hom).obj Y,
          (R.obj x).fiber.π ≫ φ = lift (E.map ((mixedChartRho a Z.stack Z.action).app x))
            (ev (W.obj x).fiber).hom ≫ cover ∧
          ((yr.left.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as = χMixed.inv.app x ≫ φ.left := by
  intro G Z P q B cF W R E χMixed Pmod
  let : ModObj G.X X := Mod.scalarRestriction ρ.hom.hom X
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let YOver : Over S := (Over.map B.hom).obj Y
  let bZ := StackOver.twoFibreProductSnd q a.classifying
  let zF := map (a.principalProjection q).left
  let χ := Functor.isoWhiskerLeft (zF ⋙ cF) (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val
  let ρChart := mixedChartRho a Z.stack Z.action
  obtain ⟨hAssPb, hAssInv⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAss
  obtain ⟨hρLift, hρ_base_left⟩ := mixedChartRho_isHomLift a Z.stack Z.action
  obtain ⟨sectionMap, hsectionMap_split, hsecApp_u⟩ := exists_mixedChartSection a Z.stack Z.action
  have hAction : Z.action.action =
      (schemeActionPoints G X ⋙ discreteCat.{0, 1}).toPseudofunctor' :=
    schemeActionEquivariantChowStack_action_eq_schemeActionPoints T X ρ
  obtain ⟨mkEq, ev, hev_mk, hev_hom, hev_inj, hSubEq, hev_precomp, hev_at⟩ :=
    schemeAction_equivariantMaps_with_at G X Z.action rep hAction
  obtain ⟨yrLeft, φDesc, hφDesc, hyrLeft_app, hyrLeft_Yhom⟩ :=
    exists_mixedChartYr_gen G (⟨B, a.pair.torsorObject⟩ : H.CoGrothendieck) X Y cover
      hAssPb hAssInv (a.mixed q).X.toSchPseudofunctor R χMixed ρChart
      (fun x => x.fiber.snd.down.as) hρ_base_left
      (fun x => ev (W.obj x).fiber)
      (fun {x₁ x₂} m => by
        have h1 : ev (W.obj x₁).fiber =
            ev ((coherentEquivariantMapsPrecomp G Z.action ((torsorTotalSpace G).map (R.map m))).obj
              (W.obj x₂).fiber) := hev_hom (W.map m).fiber
        exact (congrArg Mod.Hom.hom (h1.trans
          (hev_precomp ((torsorTotalSpace G).map (R.map m)) (W.obj x₂).fiber))).symm)
  let yr : StackOver.Hom (a.mixed q) (Rep YOver) :=
    StackOver.Hom.mk' yrLeft (fun V y => by
      change ((yrLeft.app ⟨op V⟩).toFunctor.obj y).down.as ≫ (Y.hom ≫ B.hom) = (a.mixed q).str y
      rw [← Category.assoc, hyrLeft_Yhom V y]
      exact bZ.str_app V y)
  have hChart : MixedAssociatedBundleQuotientChart a Z.stack Z.action X YOver rep cover yr := by
    apply MixedAssociatedBundleQuotientChart.mk
    refine ⟨ρChart, sectionMap, hρLift, hsectionMap_split, fun x => ?_⟩
    refine ⟨hsecApp_u x, ?_⟩
    let w := W.obj (zF.obj x)
    let rObj := R.obj (zF.obj x)
    let u := sectionMap.app x ≫ E.map (ρChart.app (zF.obj x))
    let f : rObj.base ⟶ X :=
      ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
        K.obj ⟨op rObj.base⟩) rep)).toFunctor.obj
          (coherentEquivariantMap_at G Z.action ((torsorTotalSpace G).obj rObj)
            rObj.base (sectionMap.app x) w.fiber)).down.as
    have hf : f = sectionMap.app x ≫ (ev w.fiber).hom :=
      hev_at rObj.base (sectionMap.app x) w.fiber
    have hsplit_x : sectionMap.app x ≫ rObj.fiber.π = 𝟙 rObj.base :=
      congrArg (fun τ => τ.app x) hsectionMap_split
    have hlhs_over : lift u f ≫ cover = φDesc (zF.obj x) :=
      (congrArg (· ≫ cover) ((congrArg (lift u) hf).trans (comp_lift _ _ _).symm)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (sectionMap.app x ≫ ·) (hφDesc (zF.obj x)).symm).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ φDesc (zF.obj x)) hsplit_x).trans (Category.id_comp _)))))
    have hhi : χ.hom.app x ≫ χMixed.inv.app (zF.obj x) = 𝟙 rObj.base.left :=
      congrArg (fun τ => τ.app (zF.obj x)) χMixed.hom_inv_id
    have hrhs : χ.hom.app x ≫
        ((yrLeft.app ⟨op (zF.obj x).base⟩).toFunctor.obj (zF.obj x).fiber).down.as =
        (φDesc (zF.obj x)).left :=
      (congrArg (χ.hom.app x ≫ ·) (hyrLeft_app (zF.obj x).base (zF.obj x).fiber)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (φDesc (zF.obj x)).left) hhi).trans (Category.id_comp _)))
    exact (congrArg CommaMorphism.left hlhs_over).trans hrhs.symm
  exact ⟨mkEq, ev, yr, hev_mk, hev_hom, hev_inj, hSubEq, hev_precomp, hChart, hyrLeft_Yhom,
    fun x => ⟨φDesc x, hφDesc x, hyrLeft_app x.base x.fiber⟩⟩

end HodgeAtoms
