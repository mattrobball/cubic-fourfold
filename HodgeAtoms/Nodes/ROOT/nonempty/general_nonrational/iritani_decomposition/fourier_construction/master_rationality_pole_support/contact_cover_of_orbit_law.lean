module

public import HodgeAtoms.Nodes.«def».analytic_line_linearization
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.ContactCoverLine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_orbit_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_orbit_restrict
import StacksFrontier.AlgebraicGeometry.Groupoids.DescentIso

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

attribute [local instance high] Pi.mulAction SubMulAction.mulAction
attribute [local irreducible] CartesianMonoidalCategory.lift
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

open Scheme.Modules CartesianMonoidalCategory MonoidalCategory


open Stacks.Groupoids

/-- Apply the restricted group formula to the two pullbacks of an orbit isomorphism. -/
theorem contact_orbit_restrict_law {D R Tgt X : Scheme.{0}} (k : R ⟶ Tgt)
    (a p : Tgt ⟶ X) (a' p' : R ⟶ X) (ha : a' = k ≫ a) (hp : p' = k ≫ p)
    (M : X.Modules) (φ : (pullback a).obj M ≅ (pullback p).obj M)
    (ψ : (pullback a').obj M ≅ (pullback p').obj M)
    (hψ : ψ = (pullbackCongr ha).app M ≪≫ (pullbackComp k a).symm.app M ≪≫
      (pullback k).mapIso φ ≪≫ (pullbackComp k p).app M ≪≫ (pullbackCongr hp).symm.app M)
    (u : D ⟶ R) (z : D ⟶ Tgt) (hz : u ≫ k = z)
    {V W : Scheme.{0}} (r r' : D ⟶ V) (cover : V ⟶ W) (q : V ⟶ X)
    (N : W.Modules) (e : (pullback cover).obj N ≅ (pullback q).obj M)
    (hw : r' ≫ cover = r ≫ cover)
    (law : ContactOrbitLaw r r' cover q u a' p' N M e ψ.hom hw) :
    ∃ (hw : r' ≫ cover = r ≫ cover) (h₁ : r' ≫ q = z ≫ a) (h₂ : z ≫ p = r ≫ q),
      (pullback r').map e.hom ≫ (pullbackComp r' q).hom.app M ≫
        (pullbackCongr h₁).hom.app M ≫ (pullbackComp z a).inv.app M ≫
        (pullback z).map φ.hom ≫ (pullbackComp z p).hom.app M ≫
        (pullbackCongr h₂).hom.app M =
      (pullbackComp r' cover).hom.app N ≫ (pullbackCongr hw).hom.app N ≫
        (pullbackComp r cover).inv.app N ≫ (pullback r).map e.hom ≫
        (pullbackComp r q).hom.app M := by
  obtain ⟨hf, hg, heq⟩ := law
  have hf' : r' ≫ q = z ≫ a := by rw [hf, ha, ← Category.assoc, hz]
  have hg' : z ≫ p = r ≫ q := by rw [← hg, hp, ← Category.assoc, hz]
  have hr := contact_orbit_restrict k a p a' p' ha hp M φ ψ hψ _ _ hz _ _ hf.symm hg hf' hg'
  rw [hr] at heq
  refine ⟨hw, hf', hg', ?_⟩
  simp only [reindexHom, Category.assoc] at heq
  exact heq

/-- Lift changes of point representatives to the coordinate group. -/
abbrev ContactOrbitPointLift {I : Type} {D U X W H : Over S} (G : Grp (Over S))
    [ModObj G.X U] (f : G.X ⟶ H) (cover : U ⊗ X ⟶ W)
    (tr : I → (D ⟶ U) → (D ⟶ U)) (tx : I → (D ⟶ X) → (D ⟶ X)) (tg : I → (D ⟶ H)) : Prop :=
    ∀ (t : I) (u : D ⟶ U) (x : D ⟶ X),
      let r := lift u x
      let r' := lift (tr t u) (tx t x)
      ∃ h : D ⟶ G.X, h ≫ f = tg t ∧
        h • (r ≫ fst U X) = r' ≫ fst U X ∧ r'.left ≫ cover.left = r.left ≫ cover.left

/-- The orbit compatibility of an isomorphism after restriction of scalars. -/
abbrev ContactOrbitInput {U X W : Over S} (G : Grp (Over S)) [ModObj G.X U]
    (cover : U ⊗ X ⟶ W)
    (M : W.left.Modules) (L : X.left.Modules)
    (a' p' : (G.X ⊗ X).left ⟶ X.left) (ψ : (pullback a').obj L ≅ (pullback p').obj L) : Prop :=
    ∃ e : (pullback cover.left).obj M ≅ (pullback (snd U X).left).obj L,
      ∀ (A : Over S) (r r' : A ⟶ U ⊗ X) (g : A ⟶ G.X) (c : A ⟶ X)
        (hw : r'.left ≫ cover.left = r.left ≫ cover.left),
        g • (r ≫ fst U X) = r' ≫ fst U X → r.left ≫ (snd U X).left = c.left →
        ∀ (w : A.left ⟶ (G.X ⊗ X).left), (lift g c).left = w →
        ContactOrbitLaw r.left r'.left cover.left (snd U X).left w a' p' M L e ψ.hom hw

/-- Transfer the comparison on a cover along a group morphism, using a lift
of each change of representative to the acting group. -/
theorem contact_orbit_change_group {I : Type} {D U X W H : Over S} (G : Grp (Over S))
    [ModObj G.X U] (f : G.X ⟶ H) (cover : U ⊗ X ⟶ W)
    (tr : I → (D ⟶ U) → (D ⟶ U)) (tx : I → (D ⟶ X) → (D ⟶ X)) (tg : I → (D ⟶ H))
    (M : W.left.Modules) (L : X.left.Modules)
    (a p : (H ⊗ X).left ⟶ X.left) (a' p' : (G.X ⊗ X).left ⟶ X.left)
    (φ : (pullback a).obj L ≅ (pullback p).obj L)
    (ψ : (pullback a').obj L ≅ (pullback p').obj L) :
    let k := (f ▷ X).left
    (∃ (ha : a' = k ≫ a) (hp : p' = k ≫ p),
      ψ = (pullbackCongr ha).app L ≪≫ (pullbackComp k a).symm.app L ≪≫
        (pullback k).mapIso φ ≪≫ (pullbackComp k p).app L ≪≫
        (pullbackCongr hp).symm.app L) →
    ContactOrbitPointLift G f cover tr tx tg →
    ContactOrbitInput G cover M L a' p' ψ →
    ContactOrbitComparison cover tr tx tg M L a p φ := by
  intro k hlin pts law
  unfold ContactOrbitComparison
  intro q
  obtain ⟨ha, hp, hlin⟩ := hlin
  obtain ⟨e, he⟩ := law
  refine ⟨e, ?_⟩
  intro t u x _ _ _ rfl rfl rfl
  obtain ⟨h, hh, hsm, hw⟩ := pts t u x
  have hz : (lift h x).left ≫ k = (lift (tg t) x).left := by
    change (lift h x ≫ (f ▷ X)).left = _
    rw [lift_whiskerRight, hh]
  exact contact_orbit_restrict_law k a p a' p' ha hp L φ ψ hlin (lift h x).left
    (lift (tg t) x).left hz (lift u x).left (lift (tr t u) (tx t x)).left cover.left q M e hw
    (he D _ _ h x hw hsm (congrArg Over.Hom.left (lift_snd u x)) _ rfl)

/-- Convert the orbit law for the restricted group into the specified
linearization on the original line, over a labelled point chart. -/
theorem contact_cover_of_orbit_law
    {X₀ : Scheme.{0}} (x₀ : X₀ ⟶ S) (act : ModObj (T₀).X (Over.mk x₀))
    (L : InvertibleSheaf X₀)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X₀ x₀ act L.obj)
    (f : T ⟶ T₀) (s : ℕ) (U W : Over S) [ModObj (T).X U]
    (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
    (cover : U ⊗ (Over.mk x₀) ⟶ W) (M : InvertibleSheaf W.left) :
    letI := act
    letI : ModObj (T).X (Over.mk x₀) := Mod.scalarRestriction f.hom.hom (Over.mk x₀)
    let k := (f.hom.hom ▷ Over.mk x₀).left
    let a := (ModObj.smul (M := (T₀).X) (X := Over.mk x₀)).left
    let p := (snd (T₀).X (Over.mk x₀)).left
    let a' := (ModObj.smul (M := (T).X) (X := Over.mk x₀)).left
    let p' := (snd (T).X (Over.mk x₀)).left
    ∀ (lin' : CoherentLinearizationGeneral (G := (T).X) x₀ L.obj),
    (∃ (ha : a' = k ≫ a) (hp : p' = k ≫ p),
      (contactLineIso (Over.mk x₀) (Mod.scalarRestriction f.hom.hom (Over.mk x₀)) L lin') = (pullbackCongr ha).app L.obj ≪≫ (pullbackComp k a).symm.app L.obj ≪≫
        (pullback k).mapIso (contactLineIso (Over.mk x₀) act L lin) ≪≫ (pullbackComp k p).app L.obj ≪≫
        (pullbackCongr hp).symm.app L.obj) →
    ContactOrbitPointLift (I := ℂˣ) (D := Over.mk (𝟙 S)) T f.hom.hom cover
        (contactTranslatedU coordinates) (contactTranslatedX (Over.mk x₀) act) contactTranslatedT →
    ContactOrbitInput T cover M.obj L.obj a' p' (contactLineIso (Over.mk x₀) (Mod.scalarRestriction f.hom.hom (Over.mk x₀)) L lin') →
    ContactCoverLine (Over.mk x₀) act L lin s U W coordinates cover M := by
  let := act
  let : ModObj (T).X (Over.mk x₀) := Mod.scalarRestriction f.hom.hom (Over.mk x₀)
  refine fun lin' => ?_
  exact contact_orbit_change_group (I := ℂˣ) (D := Over.mk (𝟙 S)) (H := (T₀).X) T f.hom.hom cover
    (contactTranslatedU coordinates) (contactTranslatedX (Over.mk x₀) act) contactTranslatedT
    M.obj L.obj (ModObj.smul (M := (T₀).X) (X := Over.mk x₀)).left
    (snd (T₀).X (Over.mk x₀)).left (ModObj.smul (M := (T).X) (X := Over.mk x₀)).left
    (snd (T).X (Over.mk x₀)).left (contactLineIso (Over.mk x₀) act L lin) (contactLineIso (Over.mk x₀) (Mod.scalarRestriction f.hom.hom (Over.mk x₀)) L lin')

end HodgeAtoms
