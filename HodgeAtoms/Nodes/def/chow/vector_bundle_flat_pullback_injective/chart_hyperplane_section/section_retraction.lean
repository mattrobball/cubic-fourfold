module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.section_top
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.section_family
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_retraction
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_global
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_nowhere_vanishing_bridge
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The multiplicative identity, as a section of the unit module at the top open. -/
private def unitOneTop (S : Scheme.{u}) : Γ(𝟙_ S.Modules, ⊤) :=
  (1 : S.ringCatSheaf.obj.obj (op ⊤))

/-- On an open `V` of a scheme `S`, if `ρ` is a retraction of the pullback of a section
`φ : 𝒪_S ⟶ N` (up to the unit isomorphism), then `ρ` sends the pulled-back restriction of
the global section `φ(1)` to `1`. -/
private theorem retraction_apply_pullback_section_eq_one {S : Scheme.{u}} (V : S.Opens)
    (N : S.Modules) (φ : 𝟙_ S.Modules ⟶ N)
    (ρ : (Scheme.Modules.pullback V.ι).obj N ⟶ 𝟙_ V.toScheme.Modules)
    (hρ : (Scheme.Modules.pullbackObjUnitIso V.ι).inv ≫
      (Scheme.Modules.pullback V.ι).map φ ≫ ρ = 𝟙 _) :
    ρ.app ⊤ (V.ι.pullbackSectionsLE N V ⊤ (by simp)
      (N.presheaf.map (homOfLE le_top : V ⟶ ⊤).op
        (φ.app ⊤ (unitOneTop S)))) =
      (1 : Γ(V.toScheme, ⊤)) := by
  have hρeq : (Scheme.Modules.pullback V.ι).map φ ≫ ρ =
      (Scheme.Modules.pullbackObjUnitIso V.ι).hom := by
    have hc := congrArg (fun ψ => (Scheme.Modules.pullbackObjUnitIso V.ι).hom ≫ ψ) hρ
    simp only [Iso.hom_inv_id_assoc, Category.comp_id] at hc
    exact hc
  rw [Scheme.Hom.pullbackSectionsLE_map V.ι N ⊤ ⊤ (by simp)]
  have hnat := Scheme.Hom.pullbackSectionsLE_naturality V.ι (𝟙_ S.Modules) ⊤
    (⊤ : V.toScheme.Opens) V.ι.preimage_top.ge φ (unitOneTop S)
  have happ := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.app ⊤) hρeq)
    (V.ι.pullbackSectionsLE (𝟙_ S.Modules) ⊤ ⊤ V.ι.preimage_top.ge (unitOneTop S))
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at happ
  rw [hnat, pullbackObjUnitIso_pullbackSectionsLE] at happ
  exact happ.trans (map_one (V.ι.appLE ⊤ ⊤ V.ι.preimage_top.ge).hom)

/-- Transport a retraction existence statement across an equality of the coefficient
module, by substitution on the equality. -/
private theorem exists_retraction_of_obj_eq {S T : Scheme.{u}} (ι : T ⟶ S)
    {G G' : S.Modules} (h : G = G') {φ : 𝟙_ S.Modules ⟶ G} {φ' : 𝟙_ S.Modules ⟶ G'}
    (hex : ∃ ρ : (Scheme.Modules.pullback ι).obj G' ⟶ 𝟙_ T.Modules,
      (Scheme.Modules.pullbackObjUnitIso ι).inv ≫
        (Scheme.Modules.pullback ι).map φ' ≫ ρ = 𝟙 _)
    (hφ : φ ≫ eqToHom h = φ') :
    ∃ ρ : (Scheme.Modules.pullback ι).obj G ⟶ 𝟙_ T.Modules,
      (Scheme.Modules.pullbackObjUnitIso ι).inv ≫
        (Scheme.Modules.pullback ι).map φ ≫ ρ = 𝟙 _ := by
  subst h
  simp only [eqToHom_refl, Category.comp_id] at hφ
  obtain ⟨ρ, hρ⟩ := hex
  exact ⟨ρ, by rw [hφ]; exact hρ⟩

/-- The scheme realization of the pullback of `q^*E ⊗ 𝒪(-1)^∨` along `i` at a test point
`x` is the tensor product realization at the image point. -/
private theorem pullback_tensorDual_obj_eq {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    {Z : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom Z (projectiveCompletionProjPair X hX E hE).1.X)
    (x : Z.toSchPseudofunctor.CoGrothendieck) :
    ((stackFiniteLocallyFree_pullback i
        (projectiveCompletionTensorDual X hX E hE)).pullback x).obj =
      ((stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E)
          (stackFiniteLocallyFree_dual (projectiveCompletionTaut X hX E hE).line)).pullback
        ((Pseudofunctor.CoGrothendieck.map i).obj x)).obj :=
  congrArg (fun F => F.obj)
    (stackFiniteLocallyFree_pullback_pullback i (projectiveCompletionTensorDual X hX E hE) x)

/-- At a test-scheme point `y` of `P = P_X(E ⊕ 𝒪_X)` where the coordinate `a_y` vanishes,
the coordinate `b_y : L_y ⟶ q^*E_y` induces a local retraction of the pulled-back section
`sectionOfFLFHom b_y` around every point `p ∈ y.base`, stated for `q^*E ⊗ 𝒪(-1)^∨`. -/
private theorem projectiveCompletion_coordB_local_retraction_tensorDual
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X)
    {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck)
    (ha_zero : projectiveCompletionCoordAAtPoint X hX E hE y = 0)
    (p : y.base) :
    ∃ (W : TopologicalSpace.OpenNhds p)
      (ρ_W : (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : y.base.Opens))).obj
        ((stackFiniteLocallyFree_tensor
            (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E)
            (stackFiniteLocallyFree_dual (projectiveCompletionTaut X hX E hE).line)).pullback y).obj ⟶
        𝟙_ (Scheme.Opens.toScheme (W.val : y.base.Opens)).Modules),
      (Scheme.Modules.pullbackObjUnitIso (Scheme.Opens.ι (W.val : y.base.Opens))).inv ≫
        (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : y.base.Opens))).map
          (sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX E hE y)) ≫ ρ_W = 𝟙 _ := by
  obtain ⟨W, ρ', hρ'⟩ :=
    projectiveCompletion_coordB_local_retraction X hX E hE y ha_zero p
  refine ⟨W, ?_⟩
  exact exists_retraction_of_obj_eq (Scheme.Opens.ι (W.val : y.base.Opens))
    (congrArg (fun F : StackFiniteLocallyFreeModule
        (projectiveCompletionProjPair X hX E hE).1.X => (F.pullback y).obj)
      (congrArg (fun L : StackFiniteLocallyFreeModule
          (projectiveCompletionProjPair X hX E hE).1.X =>
        stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E) L)
        ((projectiveCompletionTaut X hX E hE).twisting_eq.trans
          (congrArg stackFiniteLocallyFree_dual
            (projectiveCompletionTaut X hX E hE).line_eq.symm)).symm))
    ⟨ρ', hρ'⟩
    (by
      rw [projectiveCompletionCoordBAtPoint_eq]
      exact Category.comp_id _)

/-- The local retraction condition at every étale chart point for a section family `σ`
of `F`: for every scheme `U`, étale chart `u` and point `p`, near `p` there is a morphism
from the pullback of `F.pullback x_U` to the unit module sending the pulled-back section
from `σ x_U` to `1`. Named over free `F` and `σ` so that applying a lemma concluding
this predicate to a concrete module compares only the arguments. -/
def IsLocalRetractionFamily {Z : StackInGroupoids.{u}} (F : StackFiniteLocallyFreeModule Z)
    (σ : ∀ x : Z.toSchPseudofunctor.CoGrothendieck, F.carrier.val.obj (op x)) : Prop :=
  ∀ (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
      Z.toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (p : U),
    let x_U := chartTestPoint U u
    ∃ (W : TopologicalSpace.OpenNhds p)
      (ρ_W : (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : U.Opens))).obj
        (F.pullback x_U).obj ⟶
        𝟙_ (Scheme.Opens.toScheme (W.val : U.Opens)).Modules),
      ρ_W.app ⊤ ((Scheme.Opens.ι (W.val : U.Opens)).pullbackSectionsLE (F.pullback x_U).obj
        W.val ⊤ (by simp)
        ((F.pullback x_U).obj.presheaf.map (homOfLE le_top : (W.val : U.Opens) ⟶ ⊤).op
          (((Scheme.Modules.pullbackId U).hom.app (F.pullback x_U).obj).val.app (op ⊤)
            ((F.pullbackIso x_U).hom.app (op (Over.mk (𝟙 x_U))) (σ x_U))))) =
        (1 : Γ((Scheme.Opens.toScheme (W.val : U.Opens)), ⊤))

/-- `IsLocalRetractionFamily F σ` unfolds to the local retraction condition for `σ`. -/
theorem isLocalRetractionFamily_iff {Z : StackInGroupoids.{u}}
    (F : StackFiniteLocallyFreeModule Z)
    (σ : ∀ x : Z.toSchPseudofunctor.CoGrothendieck, F.carrier.val.obj (op x)) :
    IsLocalRetractionFamily F σ ↔
      ∀ (U : Scheme.{u})
        (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
          Z.toSchPseudofunctor)
        (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (p : U),
        let x_U := chartTestPoint U u
        ∃ (W : TopologicalSpace.OpenNhds p)
          (ρ_W : (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : U.Opens))).obj
            (F.pullback x_U).obj ⟶
            𝟙_ (Scheme.Opens.toScheme (W.val : U.Opens)).Modules),
          ρ_W.app ⊤ ((Scheme.Opens.ι (W.val : U.Opens)).pullbackSectionsLE (F.pullback x_U).obj
            W.val ⊤ (by simp)
            ((F.pullback x_U).obj.presheaf.map (homOfLE le_top : (W.val : U.Opens) ⟶ ⊤).op
              (((Scheme.Modules.pullbackId U).hom.app (F.pullback x_U).obj).val.app (op ⊤)
                ((F.pullbackIso x_U).hom.app (op (Over.mk (𝟙 x_U))) (σ x_U))))) =
          (1 : Γ((Scheme.Opens.toScheme (W.val : U.Opens)), ⊤)) :=
  Iff.rfl

/-- At every étale chart point of `Z`, the pulled-back section family `σ` induced by the
coordinate `b` on the projective completion has a local retraction, provided the last
coordinate `a` vanishes at every image point. -/
theorem pullback_section_local_retraction {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X) {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    {Z : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom Z (projectiveCompletionProjPair X hX E hE).1.X)
    (σ : ∀ x : Z.toSchPseudofunctor.CoGrothendieck,
      (stackFiniteLocallyFree_pullback i
        (projectiveCompletionTensorDual X hX E hE)).carrier.val.obj (op x))
    (hσ_eq : ∀ x, σ x =
      ((projectiveCompletionTensorDual X hX E hE).pullbackIso
          ((Pseudofunctor.CoGrothendieck.map i).obj x)).inv.app
            (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map i).obj x))))
          ((((Scheme.Modules.pullbackId
              ((Pseudofunctor.CoGrothendieck.map i).obj x).base).inv.app
            ((projectiveCompletionTensorDual X hX E hE).pullback
              ((Pseudofunctor.CoGrothendieck.map i).obj x)).obj).val.app (op ⊤)
            (Scheme.Modules.unitHomEquivTop _
              (sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX E hE _))))))
    (hzero : ∀ (U : Scheme.{u})
      (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
        Z.toSchPseudofunctor),
      projectiveCompletionCoordAAtPoint X hX E hE
        ((Pseudofunctor.CoGrothendieck.map i).obj (chartTestPoint U u)) = 0)
    (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
      Z.toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (p : U) :
    ∃ (W : TopologicalSpace.OpenNhds p)
      (ρ_W : (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : U.Opens))).obj
        ((stackFiniteLocallyFree_pullback i
          (projectiveCompletionTensorDual X hX E hE)).pullback
            (chartTestPoint U u)).obj ⟶
        𝟙_ (Scheme.Opens.toScheme (W.val : U.Opens)).Modules),
      ρ_W.app ⊤ ((Scheme.Opens.ι (W.val : U.Opens)).pullbackSectionsLE
        ((stackFiniteLocallyFree_pullback i
          (projectiveCompletionTensorDual X hX E hE)).pullback
            (chartTestPoint U u)).obj
          W.val ⊤ (by simp)
          (((stackFiniteLocallyFree_pullback i
            (projectiveCompletionTensorDual X hX E hE)).pullback
              (chartTestPoint U u)).obj.presheaf.map
            (homOfLE le_top : (W.val : U.Opens) ⟶ ⊤).op
            (((Scheme.Modules.pullbackId U).hom.app
              ((stackFiniteLocallyFree_pullback i
                (projectiveCompletionTensorDual X hX E hE)).pullback
                  (chartTestPoint U u)).obj).val.app (op ⊤)
              (((stackFiniteLocallyFree_pullback i
                (projectiveCompletionTensorDual X hX E hE)).pullbackIso
                  (chartTestPoint U u)).hom.app
                    (op (Over.mk (𝟙 (chartTestPoint U u))))
                    (σ (chartTestPoint U u)))))) =
        (1 : Γ((Scheme.Opens.toScheme (W.val : U.Opens)), ⊤)) := by
  obtain ⟨W, ρcor, hρcor⟩ :=
    projectiveCompletion_coordB_local_retraction_tensorDual X hX E hE
      ((Pseudofunctor.CoGrothendieck.map i).obj (chartTestPoint U u)) (hzero U u) p
  obtain ⟨ρ_W, hρ_W⟩ := exists_retraction_of_obj_eq (Scheme.Opens.ι (W.val : U.Opens))
    (pullback_tensorDual_obj_eq X hX E hE i (chartTestPoint U u)) ⟨ρcor, hρcor⟩
    (by exact Category.comp_id _)
  refine ⟨W, ρ_W, ?_⟩
  have hsTop : ((Scheme.Modules.pullbackId U).hom.app
        ((stackFiniteLocallyFree_pullback i
          (projectiveCompletionTensorDual X hX E hE)).pullback (chartTestPoint U u)).obj).val.app (op ⊤)
      (((stackFiniteLocallyFree_pullback i
          (projectiveCompletionTensorDual X hX E hE)).pullbackIso (chartTestPoint U u)).hom.app
          (op (Over.mk (𝟙 (chartTestPoint U u)))) (σ (chartTestPoint U u))) =
      ((((stackFiniteLocallyFree_pullback
            (projectiveCompletionProjPair X hX E hE).2.left E).pullback
          ((Pseudofunctor.CoGrothendieck.map i).obj (chartTestPoint U u))) ⊗
          ((projectiveCompletionTaut X hX E hE).line.pullback
            ((Pseudofunctor.CoGrothendieck.map i).obj (chartTestPoint U u))).dual).obj.unitHomEquivTop
        (sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX E hE
          ((Pseudofunctor.CoGrothendieck.map i).obj (chartTestPoint U u))))) :=
    pullback_section_top i _ _ (projectiveCompletionCoordBAtPoint X hX E hE) σ hσ_eq
      (chartTestPoint U u)
  have hunit := Scheme.Modules.unitHomEquivTop_apply _
    (sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX E hE
      ((Pseudofunctor.CoGrothendieck.map i).obj (chartTestPoint U u))))
  rw [hsTop, hunit]
  exact retraction_apply_pullback_section_eq_one (W.val : U.Opens) _
    (sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX E hE
      ((Pseudofunctor.CoGrothendieck.map i).obj (chartTestPoint U u)))) ρ_W hρ_W

/-- The local retraction for the pulled-back section family `σ`, in the named predicate
form `IsLocalRetractionFamily`. Proved here, over the free variables of
`pullback_section_local_retraction`, so that applying it to a concrete module in another
file compares only the predicate arguments. -/
theorem pullback_section_local_retraction_family {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X) {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    {Z : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom Z (projectiveCompletionProjPair X hX E hE).1.X)
    (σ : ∀ x : Z.toSchPseudofunctor.CoGrothendieck,
      (stackFiniteLocallyFree_pullback i
        (projectiveCompletionTensorDual X hX E hE)).carrier.val.obj (op x))
    (hσ_eq : ∀ x, σ x =
      ((projectiveCompletionTensorDual X hX E hE).pullbackIso
          ((Pseudofunctor.CoGrothendieck.map i).obj x)).inv.app
            (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map i).obj x))))
          ((((Scheme.Modules.pullbackId
              ((Pseudofunctor.CoGrothendieck.map i).obj x).base).inv.app
            ((projectiveCompletionTensorDual X hX E hE).pullback
              ((Pseudofunctor.CoGrothendieck.map i).obj x)).obj).val.app (op ⊤)
            (Scheme.Modules.unitHomEquivTop _
              (sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX E hE _))))))
    (hzero : ∀ (U : Scheme.{u})
      (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
        Z.toSchPseudofunctor),
      projectiveCompletionCoordAAtPoint X hX E hE
        ((Pseudofunctor.CoGrothendieck.map i).obj (chartTestPoint U u)) = 0) :
    IsLocalRetractionFamily
      (stackFiniteLocallyFree_pullback i (projectiveCompletionTensorDual X hX E hE)) σ :=
  (isLocalRetractionFamily_iff _ σ).mpr (fun U u hu p =>
    pullback_section_local_retraction X hX E hE i σ hσ_eq hzero U u hu p)

end HodgeAtoms.Stack
