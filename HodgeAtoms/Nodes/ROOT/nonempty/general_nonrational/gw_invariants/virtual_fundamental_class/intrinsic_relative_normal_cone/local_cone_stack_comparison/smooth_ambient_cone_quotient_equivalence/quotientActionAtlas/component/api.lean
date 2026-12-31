module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionStructure

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient


attribute [local instance] CategoryTheory.uliftCategory

lemma ConeQuotientSetup.pointwiseNatIso_hom_app {Y : Scheme.{0}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {D : Type*} [Category D] (A B : (schemeStack Y).toSchPseudofunctor.obj V ⥤ D)
    (e : ∀ c, A.obj c ≅ B.obj c) (c : (schemeStack Y).toSchPseudofunctor.obj V) :
    (ConeQuotientSetup.pointwiseNatIso A B e).hom.app c = (e c).hom := by
  unfold ConeQuotientSetup.pointwiseNatIso
  rfl

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

-- `fibAt` and `atlasTrans` are used through their API lemmas only: unfolding them is very slow.
attribute [local irreducible] fibAt atlasTrans

lemma actIsoOf_hom (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H)
    (N : S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩)
    (κ : S.fibFunctor T ⋙ N ≅ S.scaleQ T r ⋙ S.fibFunctor T)
    {a a' : S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩}
    (hy : a' = (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T r d)))
    (ha : (S.fibFunctor T).obj (S.trivialQuotObj T d) = a) :
    (S.actIsoOf T r d N κ hy ha).hom =
      eqToHom hy ≫ (S.fibFunctor T).map (S.trivialQuotObjScaleIso T r d).inv ≫
        κ.inv.app (S.trivialQuotObj T d) ≫ N.map (eqToHom ha) := by
  unfold actIsoOf
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv]

/-- The pointwise intertwiner of the atlas at the point of the cone given by `v`. -/
lemma atlasActAt_mk (U : Scheme.{0}) (r : Γ(U, ⊤)) (v : U ⟶ S.H.left)
    (h₁ : (S.atlasTrans.app ⟨op U⟩).toFunctor.obj ((S.coneScaling.1.m U r).obj ⟨⟨v⟩⟩) =
      (S.fibFunctor (Over.mk (v ≫ S.H.hom))).obj (S.trivialQuotObj (Over.mk (v ≫ S.H.hom))
        (S.scalePt (Over.mk (v ≫ S.H.hom)) r (Over.homMk v rfl))))
    (h₂ : (S.fibFunctor (Over.mk (v ≫ S.H.hom))).obj (S.trivialQuotObj (Over.mk (v ≫ S.H.hom)) (Over.homMk v rfl)) =
      (S.atlasTrans.app ⟨op U⟩).toFunctor.obj ⟨⟨v⟩⟩) :
    S.atlasActAt U r ⟨⟨v⟩⟩ = S.actIsoOf (Over.mk (v ≫ S.H.hom)) r (Over.homMk v rfl)
      (S.quotientAction.m U r) (S.compareM (Over.mk (v ≫ S.H.hom)) r) h₁ h₂ := by
  delta atlasActAt
  exact rfl

/-- At a point `c` of the cone equal to the point given by `d`, the pointwise intertwiner of the
atlas is `actIsoOf` at `d`. Use this rather than unfolding `atlasActAt`, which is slow. -/
lemma atlasActAt_eq (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H)
    (c : (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩) (hc : c = ⟨⟨d.left⟩⟩)
    (h₁ : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ((S.coneScaling.1.m T.left r).obj c) =
      (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T r d)))
    (h₂ : (S.fibFunctor T).obj (S.trivialQuotObj T d) =
      (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj c) :
    S.atlasActAt T.left r c =
      S.actIsoOf T r d (S.quotientAction.m T.left r) (S.compareM T r) h₁ h₂ := by
  subst hc
  obtain ⟨U, g, rfl⟩ : ∃ (U : Scheme.{0}) (g : U ⟶ X), Over.mk g = T := ⟨_, T.hom, rfl⟩
  obtain ⟨u, w, rfl⟩ : ∃ (u : U ⟶ S.H.left) (w : u ≫ S.H.hom = g), Over.homMk u w = d :=
    ⟨d.left, Over.w d, Over.OverMorphism.ext rfl⟩
  subst w
  exact S.atlasActAt_mk (Over.mk (u ≫ S.H.hom)).left r u h₁ h₂

/-- The components of the atlas intertwiner are the pointwise ones. -/
lemma atlasActMod_hom_app (T : Scheme.{0}) (r : Γ(T, ⊤))
    (c : (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩) :
    (S.atlasActMod T r).hom.app c = (S.atlasActAt T r c).hom := by
  delta atlasActMod
  exact pointwiseNatIso_hom_app _ _ _ c

/-- The component of the atlas intertwiner at a point equal to a given point of the cone. -/
lemma atlasActMod_app (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H)
    (c : (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩) (hc : c = ⟨⟨d.left⟩⟩)
    (h₁ : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ((S.coneScaling.1.m T.left r).obj c) =
      (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T r d)))
    (h₂ : (S.fibFunctor T).obj (S.trivialQuotObj T d) =
      (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj c) :
    (S.atlasActMod T.left r).hom.app c =
      eqToHom h₁ ≫ (S.fibFunctor T).map (S.trivialQuotObjScaleIso T r d).inv ≫
        (S.compareM T r).inv.app (S.trivialQuotObj T d) ≫
        (S.quotientAction.m T.left r).map (eqToHom h₂) := by
  exact (S.atlasActMod_hom_app T.left r c).trans
    ((congrArg Iso.hom (S.atlasActAt_eq T r d c hc h₁ h₂)).trans
      (S.actIsoOf_hom T r d (S.quotientAction.m T.left r) (S.compareM T r) h₁ h₂))

lemma compareM_zero (T : Over X) (x : S.Q.obj ⟨op T⟩) :
    (S.quotientAction.zeroIso T.left).hom.app ((S.fibFunctor T).obj x) =
      (S.compareM T 0).hom.app x ≫
        (S.fibFunctor T).map ((S.scaleQZeroIso T).hom.app x) ≫
        eqToHom (by rw [S.quotientAction_zeroSection]; exact (S.zeroSectionTrans_obj T.hom).symm) :=
  S.quotientAction_zeroIso_app T x

lemma atlasZeroMod_hom_app (T : Scheme.{0}) (a : T ⟶ X) :
    (S.atlasZeroMod.hom.as.app ⟨op T⟩).toNatTrans.app
      (show (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩) =
      eqToHom (S.atlasZero_obj a) := by
  rfl

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
