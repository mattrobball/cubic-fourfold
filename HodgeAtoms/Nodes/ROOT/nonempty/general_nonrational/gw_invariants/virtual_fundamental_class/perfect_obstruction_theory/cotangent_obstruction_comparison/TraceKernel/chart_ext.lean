module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_core
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false


local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)


open MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false

/-- Test a map on the inverse images of differentials of all local functions. -/
theorem traceKernel_pullback_ext {V Y S : Scheme.{u}} (q : Y ⟶ S) (a : V ⟶ Y)
    {N : V.Modules} (f g : (Scheme.Modules.pullback a).obj (schemeDifferentialPair q).1 ⟶ N)
    (h : ∀ (W : Y.Opens) (x : Γ(Y,W)),
      let z := ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
        (schemeDifferentialPair q).1).app W ((schemeDifferentialPair q).2.d x)
      f.app (a ⁻¹ᵁ W) z = g.app (a ⁻¹ᵁ W) z) : f = g := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv _ _).injective
  let α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} q.base).homEquiv
    S.sheaf Y.sheaf).symm ⟨q.c⟩
  apply (sheafDifferentialPair_universal α ((Scheme.Modules.pushforward a).obj N)).1
  apply PresheafOfModulesOfCommRing.Derivation.ext
  funext W
  apply AddMonoidHom.ext
  intro x
  exact h W.unop x

/-- The coefficient on a chart is determined by its values on universal differentials. -/
theorem traceKernel_chart_section_ext {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    {X : AlgSpace.{u}} (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map b)
    (J : T.Modules) (hJ : J.IsQuasicoherent) (A : Charts X) :
    let N := coefficientSheaf q b J hJ X (π ≫ AlgSpace.ofScheme.map b) π rfl f hf
    let e := coefficientChartEquiv q b J hJ X (π ≫ AlgSpace.ofScheme.map b) π rfl f hf A
    let a := schemeChartToBase A (ofPresheafHom f.hom)
    ∀ D E : N.val.obj (op A), (∀ (W : Y.Opens) (x : Γ(Y,W)),
      let z := ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
        (schemeDifferentialPair q).1).app W ((schemeDifferentialPair q).2.d x)
      (e D).app (a ⁻¹ᵁ W) z = (e E).app (a ⁻¹ᵁ W) z) → D = E := by
  intro N e a D E h
  exact e.injective (traceKernel_pullback_ext q a (e D) (e E) h)

/-- Test a map from the chart differential module against an internal Hom section
on differentials of local functions, without any affineness condition on the chart. -/
theorem traceKernel_chart_differentials_ext {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    {X : AlgSpace.{u}} (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map b)
    (J : T.Modules) (hJ : J.IsQuasicoherent) :
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let Ω : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X Y f
      (schemeDifferentialPair q).1 (schemeDifferentialPair_isQuasicoherent q)
    let M : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X T π J hJ
    ∀ (φ : Ω ⟶ M) (δ : 𝟙_ (SheafOfModules.{u+1} (ringCatSheaf RC)) ⟶ (ihom Ω).obj M),
      let σ := curry ((ρ_ Ω).hom ≫ φ)
      (∀ A : Charts X,
        let e := coefficientChartEquiv q b J hJ X (π ≫ AlgSpace.ofScheme.map b) π rfl f hf A
        let a := schemeChartToBase A (ofPresheafHom f.hom)
        ∀ (W : Y.Opens) (x : Γ(Y,W)),
        let z := ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
          (schemeDifferentialPair q).1).app W ((schemeDifferentialPair q).2.d x)
        (e (σ.val.app (op A) (1 : (O X).obj.obj (op A)))).app (a ⁻¹ᵁ W) z =
        (e (δ.val.app (op A) (1 : (O X).obj.obj (op A)))).app (a ⁻¹ᵁ W) z) →
      φ = (ρ_ Ω).inv ≫ Ω ◁ δ ≫ (ihom.ev Ω).app M := by
  intro RC Ω M φ δ σ h
  have hs : σ = δ := by
    apply (SheafOfModules.unitHomEquiv ((ihom Ω).obj M)).injective
    apply Subtype.ext
    funext A
    exact traceKernel_chart_section_ext q b π f hf J hJ A.unop _ _ (h A.unop)
  rw [← hs, ← MonoidalClosed.uncurry_eq]
  dsimp only [σ]
  rw [MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
