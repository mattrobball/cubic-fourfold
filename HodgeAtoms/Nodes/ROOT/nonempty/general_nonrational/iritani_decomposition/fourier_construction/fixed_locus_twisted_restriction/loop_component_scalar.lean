module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_smoothing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "h[" T "]" => schemeStack T
local notation "π(" a "," q ")" => pulledCurves a q
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

local notation "Ground" => Spec (CommRingCat.of ℂ)
open scoped TensorProduct
attribute [local instance] BigJFixedMarkedChart.alg
local notation "cm(" x ")" => CoGrothendieck.map x
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

attribute [local instance] smallEtaleHasDerivedCategory
open CategoryTheory.Bicategory CategoryTheory.Pretriangulated

variable {D Q B B₁ B₂ : StackInGroupoids.{0}}

/-- The inverse loop acts by a specified section on a test scheme. -/
def BigJFixedLoopScalar (p : St[Q] ⟶ St[D]) (η : p ≅ p) {Y : SchPseudofunctor.{0}}
    (b : St[D] ⟶ Y) {hG : IsGroupoidValued Y} {hS : Y.IsStack Scheme.fppfTopology}
    (L : StackFiniteLocallyFreeModule ⟨Y,hG,hS⟩)
    (T : Scheme.{0}) (u : St[Q].obj ⟨op T⟩) (r : Γ(T, ⊤)) : Prop :=
  let ω := (CoGrothendieck.ι St[D] T).map ((η.inv.as.app ⟨op T⟩).toNatTrans.app u)
  ∀ s : L.carrier.val.obj (op (cm(b).obj (cm(p).obj (CoGrothendieck.mk T u)))),
    L.carrier.val.map (cm(b).map ω).op s = gammaSmul' L r s

theorem bigJFixed_loop_component_scalar {p : St[Q] ⟶ St[D]} {x : St[Q] ⟶ St[B]}
    (a : St[D] ⟶ St[B]) (e : x ≅ p ≫ a) (η : p ≅ p) (η₁ : x ≅ x)
    (he : e ≪≫ whiskerRightIso η a = η₁ ≪≫ e)
    {Y : SchPseudofunctor.{0}} (b : St[B] ⟶ Y)
    {hG : IsGroupoidValued Y} {hS : Y.IsStack Scheme.fppfTopology}
    (L : StackFiniteLocallyFreeModule ⟨Y,hG,hS⟩)
    (T : Scheme.{0}) (u : St[Q].obj ⟨op T⟩) (r : Γ(T, ⊤))
    (h : BigJFixedLoopScalar x η₁ b L T u r) :
    BigJFixedLoopScalar p η (a ≫ b) L T u r := by
  let I := CoGrothendieck.ι St[B] T
  let e' := (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩).hom.toNatTrans.app u
  let j := (η₁.inv.as.app ⟨op T⟩).toNatTrans.app u
  let k := (a.app ⟨op T⟩).toFunctor.map ((η.inv.as.app ⟨op T⟩).toNatTrans.app u)
  have hv : j ≫ e' = e' ≫ k := by
    have h' : η₁.inv ≫ e.hom = e.hom ≫ (whiskerRightIso η a).inv := by
      rw [← Category.comp_id (η₁.inv ≫ e.hom), ← (whiskerRightIso η a).hom_inv_id]
      simp only [← Category.assoc]
      rw [Category.assoc η₁.inv, show e.hom ≫ (whiskerRightIso η a).hom = η₁.hom ≫ e.hom from congrArg Iso.hom he]
      simp
    simp only [e',Pseudofunctor.StrongTrans.isoApp_hom]
    exact congrArg (fun f => (f.as.app ⟨op T⟩).toNatTrans.app u) h'
  let E := (cm(b)).mapIso (I.mapIso (asIso e'))
  unfold BigJFixedLoopScalar
  dsimp only
  intro v
  have hmap : (cm(a ≫ b)).map ((CoGrothendieck.ι St[D] T).map ((η.inv.as.app ⟨op T⟩).toNatTrans.app u)) =
      (cm(b)).map (I.map k) := by
    exact coGrothendieck_map_ι_map (a ≫ b) T _ |>.trans (coGrothendieck_map_ι_map b T _).symm
  erw [hmap]
  refine bigJFixed_square_smul L E ((cm(b)).map (I.map j)) ((cm(b)).map (I.map k)) ?_ r r ?_ h v
  · have hh := congrArg (fun f => (cm(b)).map f) (congrArg I.map hv)
    erw [I.map_comp,I.map_comp,(cm(b)).map_comp,(cm(b)).map_comp] at hh
    exact hh
  · change (𝟙 T : T ⟶ T).appTop.hom r = r
    rw [Scheme.Hom.id_appTop]
    rfl

theorem BigJFixedLoopScalar_iff (p : St[Q] ⟶ St[D]) (η : p ≅ p) {Y : SchPseudofunctor.{0}}
    (b : St[D] ⟶ Y) {hG : IsGroupoidValued Y} {hS : Y.IsStack Scheme.fppfTopology}
    (L : StackFiniteLocallyFreeModule ⟨Y,hG,hS⟩)
    (T : Scheme.{0}) (u : St[Q].obj ⟨op T⟩) (r : Γ(T, ⊤)) :
    BigJFixedLoopScalar p η b L T u r ↔
  let ω := (CoGrothendieck.ι St[D] T).map ((η.inv.as.app ⟨op T⟩).toNatTrans.app u)
  ∀ s : L.carrier.val.obj (op (cm(b).obj (cm(p).obj (CoGrothendieck.mk T u)))),
    L.carrier.val.map (cm(b).map ω).op s = gammaSmul' L r s := Iff.rfl

end HodgeAtoms.Stack
