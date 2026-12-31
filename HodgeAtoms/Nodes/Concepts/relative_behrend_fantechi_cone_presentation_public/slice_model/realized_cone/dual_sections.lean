module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.Grp.Ulift
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_pullback_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections.equivalence_sections

/-!
# Sections of the flat pullback of a map of vector bundles, read on an equivalent stack

Let `e` be an equivalence from the extension of a stack `F` over a base scheme to a stack `X`. The
flat pullback of a map of étale modules which is isomorphic to the pullback along `e` of a map of
vector bundles on `X` has, on sections over the points of `X`, the values of that map.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Pasting of three commutative squares of presheaves, the first two along functors. -/
theorem exists_pasted_isos {C₁ C₂ C₃ A B : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Category* A] [Category* B] (U : A ⥤ B) (H : C₁ ⥤ C₂) (K : C₂ ⥤ C₃)
    {P₀ P₁ : C₁ᵒᵖ ⥤ A} {Q₀ Q₁ : C₂ᵒᵖ ⥤ A} {E₀ E₁ D₀ D₁ : C₃ᵒᵖ ⥤ B}
    {δ : P₀ ⟶ P₁} {δ' : Q₀ ⟶ Q₁} {ε : E₀ ⟶ E₁} {d : D₀ ⟶ D₁}
    (w₀ : P₀ ≅ H.op ⋙ Q₀) (w₁ : P₁ ≅ H.op ⋙ Q₁)
    (hw : δ ≫ w₁.hom = w₀.hom ≫ Functor.whiskerLeft H.op δ')
    (c₀ : Q₀ ⋙ U ≅ K.op ⋙ E₀) (c₁ : Q₁ ⋙ U ≅ K.op ⋙ E₁)
    (hc : Functor.whiskerRight δ' U ≫ c₁.hom = c₀.hom ≫ Functor.whiskerLeft K.op ε)
    (b₀ : E₀ ≅ D₀) (b₁ : E₁ ≅ D₁) (hb : ε ≫ b₁.hom = b₀.hom ≫ d) :
    ∃ (s₀ : P₀ ⋙ U ≅ (H ⋙ K).op ⋙ D₀) (s₁ : P₁ ⋙ U ≅ (H ⋙ K).op ⋙ D₁),
      Functor.whiskerRight δ U ≫ s₁.hom = s₀.hom ≫ Functor.whiskerLeft (H ⋙ K).op d ∧
      ∀ x, s₁.hom.app x = U.map (w₁.hom.app x) ≫ c₁.hom.app (H.op.obj x) ≫
        b₁.hom.app (K.op.obj (H.op.obj x)) := by
  refine ⟨Functor.isoWhiskerRight w₀ U ≪≫ Functor.isoWhiskerLeft H.op c₀ ≪≫
      Functor.isoWhiskerLeft (H ⋙ K).op b₀,
    Functor.isoWhiskerRight w₁ U ≪≫ Functor.isoWhiskerLeft H.op c₁ ≪≫
      Functor.isoWhiskerLeft (H ⋙ K).op b₁, ?_, fun x => rfl⟩
  refine NatTrans.ext (funext fun x => ?_)
  have h1 : δ.app x ≫ w₁.hom.app x = w₀.hom.app x ≫ δ'.app (H.op.obj x) :=
    NatTrans.congr_app hw x
  have h2 : U.map (δ'.app (H.op.obj x)) ≫ c₁.hom.app (H.op.obj x) =
      c₀.hom.app (H.op.obj x) ≫ ε.app (K.op.obj (H.op.obj x)) :=
    NatTrans.congr_app hc (H.op.obj x)
  have h3 : ε.app (K.op.obj (H.op.obj x)) ≫ b₁.hom.app (K.op.obj (H.op.obj x)) =
      b₀.hom.app (K.op.obj (H.op.obj x)) ≫ d.app (K.op.obj (H.op.obj x)) :=
    NatTrans.congr_app hb _
  change U.map (δ.app x) ≫ U.map (w₁.hom.app x) ≫ c₁.hom.app (H.op.obj x) ≫
      b₁.hom.app (K.op.obj (H.op.obj x)) =
    (U.map (w₀.hom.app x) ≫ c₀.hom.app (H.op.obj x) ≫ b₀.hom.app (K.op.obj (H.op.obj x))) ≫
      d.app (K.op.obj (H.op.obj x))
  rw [← U.map_comp_assoc, h1, U.map_comp_assoc, reassoc_of% h2, h3]
  simp only [Category.assoc]

/-- A functor carries a square with two isomorphisms to such a square. -/
theorem functor_map_iso_square {A B : Type*} [Category* A] [Category* B] (G : A ⥤ B)
    {P₀ P₁ D₀ D₁ : A} {f : P₀ ⟶ P₁} {d : D₀ ⟶ D₁} (b₀ : P₀ ≅ D₀) (b₁ : P₁ ≅ D₁)
    (hb : f ≫ b₁.hom = b₀.hom ≫ d) :
    G.map f ≫ (G.mapIso b₁).hom = (G.mapIso b₀).hom ≫ G.map d := by
  rw [Functor.mapIso_hom, Functor.mapIso_hom, ← G.map_comp, hb, G.map_comp]

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option backward.isDefEq.respectTransparency false in
/-- The functions at the point of `F` given by a point `x` of the extension are the functions on the
test scheme of `x`, in the next universe. -/
theorem structureSheafAsSmall_obj_eq (x : (sliceExtension F).CoGrothendieck) :
    (site.structureSheafAsSmall.{0, 1, 1}).obj.obj (op ((sliceExtensionTotalComparison F ⋙
        (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj x)) =
      CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) := by
  have h1 : site.carrierSheaf.obj.obj (op x.fiber.1) = Scheme.Γ.obj (op x.fiber.1.base.left) :=
    congrFun (congrArg Functor.obj site.carrierSheaf_eq) (op x.fiber.1)
  have h2 : x.fiber.1.base.left = x.base := x.fiber.2
  exact congrArg (fun R : CommRingCat.{0} => CommRingCat.of (ULift.{1} R))
    (h1.trans (congrArg (fun T : Scheme.{0} => Scheme.Γ.obj (op T)) h2))

/-- Let `d` be a map of small étale modules on the extension of `F` isomorphic to the pullback along
an equivalence `e` of a map `δ` of finite locally free modules on `X`. The flat pullback of `d` has,
at the points of `F` given by the points of `X`, the sections of `δ`. The second isomorphism is
linear over the functions on the test schemes, and is computed from a given comparison `c` of the sections
of finite locally free modules with those of their flat pullbacks. -/
theorem exists_dualSections_value {X : StackInGroupoids.{0}}
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (c : ∀ N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op ⋙
            ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).obj
              ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
              site.structureSheafAsSmall.{0, 1, 1} v).obj ((SheafOfModules.restrictScalars
                (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
                  (stackFiniteLocallyFree_toEtale N)))).obj)
    (hc : ∀ {N N' : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X}
        (δ : N.carrier ⟶ N'.carrier),
      Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map δ.val)
          AddCommGrpCat.uliftFunctor.{1} ≫ (c N').hom =
        (c N).hom ≫ Functor.whiskerLeft (sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op
          ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).map
            ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
              site.structureSheafAsSmall.{0, 1, 1} v).map ((SheafOfModules.restrictScalars
                (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
                  (stackFiniteLocallyFree_toEtaleMap δ)))).hom)
    (hcs : ∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        (x : (sliceExtension F).CoGrothendieck)
        (h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj (op ((sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj x)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))))
        (a : Scheme.Γ.obj (op x.base)) (m : N.carrier.val.obj (op x)),
      (c N).hom.app (op x) (ULift.up ((show (ringCatSheaf (StackBigFlatSite.structureSheaf
          (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
          (StackOver.ofSlice F hF hStk).X.isGroupoid)).obj.obj (op x) from a) • m)) =
        (show (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj (op ((sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj x)) from
          (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
            (ULift.up a)) •
          (show ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
              site.structureSheafAsSmall.{0, 1, 1} v).obj ((SheafOfModules.restrictScalars
                (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
                  (stackFiniteLocallyFree_toEtale N))).val.obj (op ((sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj x)) from
            (c N).hom.app (op x) (ULift.up m)))
    (e : Bicategory.Equivalence (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
      X.toSchPseudofunctor)
    {N₀ N₁ : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N₁.carrier)
    {D₀ D₁ : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (sliceExtension F)))}
    (d : D₀ ⟶ D₁)
    (b₀ : (SheafOfModules.restrictScalars
      (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback e.hom N₀)) ≅ D₀)
    (b₁ : (SheafOfModules.restrictScalars
      (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback e.hom N₁)) ≅ D₁)
    (hb : (SheafOfModules.restrictScalars
      (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap e.hom δ)) ≫ b₁.hom =
      b₀.hom ≫ d) :
    ∃ (τ : Pseudofunctor.CoGrothendieck.map e.inv ⋙ Pseudofunctor.CoGrothendieck.map e.hom ≅
          𝟭 X.toSchPseudofunctor.CoGrothendieck)
      (c₀ : N₀.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (Pseudofunctor.CoGrothendieck.map e.inv ⋙ sliceExtensionTotalComparison F ⋙
            (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op ⋙
          ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).obj
            ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
              site.structureSheafAsSmall.{0, 1, 1} v).obj D₀)).obj)
      (c₁ : N₁.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (Pseudofunctor.CoGrothendieck.map e.inv ⋙ sliceExtensionTotalComparison F ⋙
            (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op ⋙
          ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).obj
            ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
              site.structureSheafAsSmall.{0, 1, 1} v).obj D₁)).obj),
      (∀ x, (τ.hom.app x).base = 𝟙 x.base) ∧
      (∀ (x : X.toSchPseudofunctor.CoGrothendieck) (m : N₁.carrier.val.obj (op x)),
        c₁.hom.app (op x) (ULift.up m) =
          ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
            site.structureSheafAsSmall.{0, 1, 1} v).map b₁.hom).val.app
              (op ((sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj ((Pseudofunctor.CoGrothendieck.map e.inv).obj x)))
            ((c (stackFiniteLocallyFree_pullback e.hom N₁)).hom.app
              (op ((Pseudofunctor.CoGrothendieck.map e.inv).obj x))
                (ULift.up (N₁.carrier.val.map (τ.hom.app x).op m)))) ∧
      Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map δ.val)
          AddCommGrpCat.uliftFunctor.{1} ≫ c₁.hom =
        c₀.hom ≫ Functor.whiskerLeft (Pseudofunctor.CoGrothendieck.map e.inv ⋙
            sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op
          ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).map
            ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
              site.structureSheafAsSmall.{0, 1, 1} v).map d)).hom ∧
      ∀ x : X.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj
            (op ((Pseudofunctor.CoGrothendieck.map e.inv ⋙ sliceExtensionTotalComparison F ⋙
              (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj x)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))),
          ∀ (a : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
              X.isGroupoid)).obj.obj (op x)) (m : N₁.carrier.val.obj (op x)),
            c₁.hom.app (op x) (ULift.up (a • m)) =
              (show (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
                  (op ((Pseudofunctor.CoGrothendieck.map e.inv ⋙ sliceExtensionTotalComparison F ⋙
                    (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj x)) from
                (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
                  (ULift.up a)) •
                (show ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
                    site.structureSheafAsSmall.{0, 1, 1} v).obj D₁).val.obj
                    (op ((Pseudofunctor.CoGrothendieck.map e.inv ⋙ sliceExtensionTotalComparison F ⋙
                      (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj x)) from
                  c₁.hom.app (op x) (ULift.up m)) := by
  obtain ⟨τ, w, hτ, hwv, hw, hws⟩ := exists_equivalence_sections_counit e
  let pull := Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
    site.structureSheafAsSmall.{0, 1, 1} v
  let G := pull ⋙ SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})) ⋙
    sheafToPresheaf _ _
  obtain ⟨s₀, s₁, hs, hsa⟩ := exists_pasted_isos AddCommGrpCat.uliftFunctor.{1}
    (Pseudofunctor.CoGrothendieck.map e.inv)
    (sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck))
    (w N₀) (w N₁) (hw δ) (c _) (c _) (hc (stackFiniteLocallyFree_pullbackMap e.hom δ))
    (G.mapIso b₀) (G.mapIso b₁) (functor_map_iso_square G b₀ b₁ hb)
  have hval : ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (m' : N₁.carrier.val.obj (op x)),
      s₁.hom.app (op x) (ULift.up m') =
        (pull.map b₁.hom).val.app (op ((sliceExtensionTotalComparison F ⋙
          (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            ((Pseudofunctor.CoGrothendieck.map e.inv).obj x)))
          ((c _).hom.app (op ((Pseudofunctor.CoGrothendieck.map e.inv).obj x))
            (ULift.up ((w N₁).hom.app (op x) m'))) := fun x m' =>
    congrArg (fun t => t (ULift.up m')) (hsa (op x))
  refine ⟨τ, s₀, s₁, hτ, fun x m => (hval x m).trans (congrArg (fun t => (pull.map b₁.hom).val.app _
      ((c _).hom.app _ (ULift.up t))) (hwv N₁ x m)), hs, fun x => ⟨structureSheafAsSmall_obj_eq F hF site
    ((Pseudofunctor.CoGrothendieck.map e.inv).obj x), fun a m => ?_⟩⟩
  let y := (Pseudofunctor.CoGrothendieck.map e.inv).obj x
  refine (hval x _).trans (Eq.trans ?_ (congrArg _ (hval x m).symm))
  refine (congrArg (fun t => (pull.map b₁.hom).val.app _ ((c _).hom.app (op y) (ULift.up t)))
    (hws N₁ x a m)).trans ?_
  refine (congrArg ((pull.map b₁.hom).val.app _) (hcs _ y
    (structureSheafAsSmall_obj_eq F hF site y) a _)).trans ?_
  exact map_smul ((pull.map b₁.hom).val.app _).hom _ _

/-- Let `d` be a map of small étale modules on the extension of `F` isomorphic to the pullback along
an equivalence `e` of a map `δ` of finite locally free modules on `X`. The flat pullback of `d` has,
at the points of `F` given by the points of `X`, the sections of `δ`. The second isomorphism is
linear over the functions on the test schemes. -/
theorem exists_dualSections {X : StackInGroupoids.{0}}
    (hM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hM v)
    (e : Bicategory.Equivalence (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
      X.toSchPseudofunctor)
    {N₀ N₁ : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N₁.carrier)
    {D₀ D₁ : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (sliceExtension F)))}
    (d : D₀ ⟶ D₁)
    (b₀ : (SheafOfModules.restrictScalars
      (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback e.hom N₀)) ≅ D₀)
    (b₁ : (SheafOfModules.restrictScalars
      (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback e.hom N₁)) ≅ D₁)
    (hb : (SheafOfModules.restrictScalars
      (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap e.hom δ)) ≫ b₁.hom =
      b₀.hom ≫ d) :
    ∃ (c₀ : N₀.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (Pseudofunctor.CoGrothendieck.map e.inv ⋙ sliceExtensionTotalComparison F ⋙
            (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op ⋙
          ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).obj
            ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
              site.structureSheafAsSmall.{0, 1, 1} v).obj D₀)).obj)
      (c₁ : N₁.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (Pseudofunctor.CoGrothendieck.map e.inv ⋙ sliceExtensionTotalComparison F ⋙
            (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op ⋙
          ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).obj
            ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
              site.structureSheafAsSmall.{0, 1, 1} v).obj D₁)).obj),
      Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map δ.val)
          AddCommGrpCat.uliftFunctor.{1} ≫ c₁.hom =
        c₀.hom ≫ Functor.whiskerLeft (Pseudofunctor.CoGrothendieck.map e.inv ⋙
            sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op
          ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).map
            ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
              site.structureSheafAsSmall.{0, 1, 1} v).map d)).hom ∧
      ∀ x : X.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj
            (op ((Pseudofunctor.CoGrothendieck.map e.inv ⋙ sliceExtensionTotalComparison F ⋙
              (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj x)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))),
          ∀ (a : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
              X.isGroupoid)).obj.obj (op x)) (m : N₁.carrier.val.obj (op x)),
            c₁.hom.app (op x) (ULift.up (a • m)) =
              (show (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
                  (op ((Pseudofunctor.CoGrothendieck.map e.inv ⋙ sliceExtensionTotalComparison F ⋙
                    (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj x)) from
                (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
                  (ULift.up a)) •
                (show ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
                    site.structureSheafAsSmall.{0, 1, 1} v).obj D₁).val.obj
                    (op ((Pseudofunctor.CoGrothendieck.map e.inv ⋙ sliceExtensionTotalComparison F ⋙
                      (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj x)) from
                  c₁.hom.app (op x) (ULift.up m)) := by
  obtain ⟨c, hc, hcs⟩ := exists_flatPullback_sections F hF hStk site hM v hv
  obtain ⟨_, c₀, c₁, _, _, h⟩ := exists_dualSections_value F hF hStk site v c hc hcs e δ d b₀ b₁ hb
  exact ⟨c₀, c₁, h⟩

end HodgeAtoms.Stack
