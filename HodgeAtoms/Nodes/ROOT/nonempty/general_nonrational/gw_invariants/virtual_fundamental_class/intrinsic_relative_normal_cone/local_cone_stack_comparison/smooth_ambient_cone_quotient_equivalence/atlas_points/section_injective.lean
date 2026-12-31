module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.pullback_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.section_detect
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactOpenGaloisDescent

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Cones CategoricalPullback
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry MonObj

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}}

/-- A morphism of atlas objects over equal projections identifies the two torsor sections. -/
lemma heq_secOfY_of_map (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T)
    (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) (hx : (S.fibFunctor (Over.mk g)).obj x = z₀)
    {Y : Over T} [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    (lift : ∀ (W : Over (Over.mk g)), x.obj.torsor.sheaf.obj.obj (op W) → (yoneda.obj S.H).obj (op W.left))
    (hfac : ∀ (W : Over (Over.mk g)) (p : x.obj.torsor.sheaf.obj.obj (op W)), S.jB W.left (lift W p) = x.obj.toB W p)
    {b : Scheme.{0}} (y₁ y₂ : b ⟶ Y.left)
    (h1 : y₁ ≫ Y.hom = y₂ ≫ Y.hom)
    (h2 : (coneOfY S hTorY eY lift y₁).left = (coneOfY S hTorY eY lift y₂).left)
    (φ : objOfY S t z₀ hz₀ g x hx hTorY eY lift hfac y₁ ⟶
      objOfY S t z₀ hz₀ g x hx hTorY eY lift hfac y₂) :
    HEq (secOfY S hTorY eY y₁) (secOfY S hTorY eY y₂) := by
  obtain ⟨q, e₁⟩ := S.objOfY_spec t z₀ hz₀ g x hx hTorY eY lift hfac y₁
  obtain ⟨q', e₂⟩ := S.objOfY_spec t z₀ hz₀ g x hx hTorY eY lift hfac y₂
  rw [e₁, e₂] at φ
  let W := (sliceEquivFwd g).obj (Over.mk (y₁ ≫ Y.hom))
  let W' := (sliceEquivFwd g).obj (Over.mk (y₂ ≫ Y.hom))
  let c := S.coneOfY hTorY eY lift y₁
  let c' := S.coneOfY hTorY eY lift y₂
  have ew : W = W' := congrArg (sliceEquivFwd g).obj (congrArg Over.mk h1)
  have ec : HEq c c' := Stacks.CategoryTheory.OverShriek.overHom_heq_of_left
    (congrArg (fun V : Over (Over.mk g) => V.left) ew) c c' (heq_of_eq h2)
  have ha := congrArg (fun a => (⟨⟨a⟩⟩ : (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op b⟩)) h2
  have hb := congrArg (fun a => (⟨⟨a⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op b⟩)) h1
  have hc := S.coneOfY_jB hTorY eY lift hfac y₁
  have hc' := S.coneOfY_jB hTorY eY lift hfac y₂
  exact S.section_heq_of_trivialQuotIsoOfSection x ew ec (hc := hc) (hc' := hc')
    (heq_of_pullback_map (F := (S.atlasTrans.app ⟨op b⟩).toFunctor) (G := (t.app ⟨op b⟩).toFunctor)
      ((S.fibFunctor W.left).mapIso (S.trivialQuotIsoOfSection x W _ c hc))
      ((S.fibFunctor W'.left).mapIso (S.trivialQuotIsoOfSection x W' _ c' hc'))
      (S.tNat t z₀ hz₀ (y₁ ≫ Y.hom)) (S.tNat t z₀ hz₀ (y₂ ≫ Y.hom)) ha hb
      (S.atlasTrans_objOver W.left c) (S.atlasTrans_objOver W'.left c') q q' _
      (S.tNat_inv_eqToHom_tNat_hom t z₀ hz₀ _ _ h1 _)
      (fun _ _ => Discrete.hom_eq) (fun _ _ => Discrete.hom_eq) φ)

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
