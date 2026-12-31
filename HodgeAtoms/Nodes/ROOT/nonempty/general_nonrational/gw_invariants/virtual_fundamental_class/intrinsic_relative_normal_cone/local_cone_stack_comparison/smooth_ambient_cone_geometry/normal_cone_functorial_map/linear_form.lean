module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_normal_cone_degree_one_embedding
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le

/-!
# Values of the linear forms attached to points of a normal cone

Restriction of the linear form of a point to an open, and its value on conormal classes in an
affine chart.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))

/-- **Restriction of linear forms.** For a natural family `j` of linear forms attached to the
points of `C`, the value of the form of a point restricted to an open `R` of its source, on the
pullback of a section, is the restriction of the value of the form of the point. -/
theorem linearForm_restrict {X : Scheme.{u}} {C : Over X} {M : X.Modules}
    (j : yoneda.obj C ⟶ LinearForms M (UnitModule X)) (T : Over X) (c : T ⟶ C)
    (R : T.left.Opens) (V : X.Opens) (hR : R ≤ T.hom ⁻¹ᵁ V)
    (hW : (⊤ : R.toScheme.Opens) ≤ R.ι ⁻¹ᵁ R)
    (hS : (⊤ : R.toScheme.Opens) ≤ (R.ι ≫ T.hom) ⁻¹ᵁ V) (s : Γ(M, V)) :
    let m : (PB T).obj M ⟶ (PB T).obj (UnitModule X) := j.app (op T) c
    let m' : (Scheme.Modules.pullback (R.ι ≫ T.hom)).obj M ⟶
        (Scheme.Modules.pullback (R.ι ≫ T.hom)).obj (UnitModule X) :=
      j.app (op (Over.mk (R.ι ≫ T.hom))) (Over.homMk R.ι rfl ≫ c)
    (m' ≫ (Scheme.Modules.pullbackObjUnitIso (R.ι ≫ T.hom)).hom).app ⊤
        ((R.ι ≫ T.hom).pullbackSectionsLE M V ⊤ hS s) =
      R.ι.appLE R ⊤ hW ((m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom).app R
        (T.hom.pullbackSectionsLE M V R hR s)) := by
  intro m m'
  have hm' : m' = (Scheme.Modules.pullbackComp R.ι T.hom).inv.app M ≫
      (Scheme.Modules.pullback R.ι).map m ≫
        (Scheme.Modules.pullbackComp R.ι T.hom).hom.app (UnitModule X) := by
    have hn : m' = Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) (f₁ := T.hom)
        (f₂ := T.hom) m R.ι (R.ι ≫ T.hom) (R.ι ≫ T.hom) rfl rfl :=
      ConcreteCategory.congr_hom
        (j.naturality (Over.homMk R.ι rfl : Over.mk (R.ι ≫ T.hom) ⟶ T).op) c
    rw [hn]
    dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
    first
      | rfl
      | (simp [Pseudofunctor.mapComp'_eq_mapComp]; done)
      | (simp [Pseudofunctor.mapComp'_eq_mapComp]; rfl)
  have hunit : (Scheme.Modules.pullbackComp R.ι T.hom).hom.app (UnitModule X) ≫
      (Scheme.Modules.pullbackObjUnitIso (R.ι ≫ T.hom)).hom =
      (Scheme.Modules.pullback R.ι).map (Scheme.Modules.pullbackObjUnitIso T.hom).hom ≫
        (Scheme.Modules.pullbackObjUnitIso R.ι).hom := by
    rw [← Scheme.Modules.pullbackObjUnitIso_comp R.ι T.hom, Iso.hom_inv_id_app_assoc]
  have h : m' ≫ (Scheme.Modules.pullbackObjUnitIso (R.ι ≫ T.hom)).hom =
      ((Scheme.Modules.pullbackComp R.ι T.hom).inv.app M ≫
        (Scheme.Modules.pullback R.ι).map (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom)) ≫
          (Scheme.Modules.pullbackObjUnitIso R.ι).hom := by
    rw [hm', Category.assoc, Category.assoc, hunit, Functor.map_comp, Category.assoc,
      Category.assoc]
  rw [h, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE T.hom M V R.ι R hR _ hW s]
  exact HodgeAtoms.pullbackObjUnitIso_pullbackSectionsLE R.ι R ⊤ hW _

/-- **The degree-one value on a chart.** For a degree-one embedding `j` of the normal cone of `i`
and a point lying in the chart over an affine open `W`, the linear form of the point sends the
conormal class of a function `x` of the ideal to the pullback of the degree-one class of `x`. -/
theorem degreeOne_embedding_class {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    {e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd (GradedChart i).toBase i)}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    (hj : IsNormalConeDegreeOneEmbedding i e j)
    (S : Over U) (c : S ⟶ Over.mk i.normalConeToBase) (W : P.affineOpens)
    (χ : S.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded))
    (hχ : c.left ≫ e.hom.left ≫ pullback.fst (GradedChart i).toBase i =
      χ ≫ (GradedChart i).cover.f W)
    (hS : (⊤ : S.left.Opens) ≤ S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1))
    (x : ↥(i.ker.ideal W ^ 1)) (hx : (x : Γ(P, W.1)) ∈ i.ker.sections W.1) :
    let m : (PB S).obj i.conormal.obj ⟶ (PB S).obj (UnitModule U) := j.app (op S) c
    (m ≫ (Scheme.Modules.pullbackObjUnitIso S.hom).hom).app ⊤
      (S.hom.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ W.1) ⊤ hS
        (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ W.1)
          (i.pullbackSections i.ker.sheaf W.1 (i.ker.sectionMk x hx)))) =
      χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) := by
  intro m
  set σ := Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ W.1)
    (i.pullbackSections i.ker.sheaf W.1 (i.ker.sectionMk x hx)) with hσ
  set ℓ : (PB S).obj i.conormal.obj ⟶ 𝟙_ S.left.Modules :=
    m ≫ (Scheme.Modules.pullbackObjUnitIso S.hom).hom with hℓ
  have h := hj.chart_eval S c W χ hχ x
  dsimp only at h
  let F : ((Scheme.Modules.pullback S.hom).obj i.conormal.obj ⟶ 𝟙_ S.left.Modules) →
      Γ(S.left, S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)) := fun k =>
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction S.hom).homEquiv _ _ k)).app W.1
      (i.ker.sectionMk x hx)
  have h₁ : F ℓ = S.left.presheaf.map (S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
      (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) := h
  have h₂ : F ℓ = ℓ.app (S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1))
      (S.hom.pullbackSections i.conormal.obj (i ⁻¹ᵁ W.1) σ) :=
    (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply i _ W.1 _).trans
      (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply S.hom ℓ (i ⁻¹ᵁ W.1) _)
  have h' := h₂.symm.trans h₁
  have h'' := congrArg (S.left.presheaf.map (homOfLE hS).op) h'
  have hr : S.left.presheaf.map (homOfLE hS).op
      (S.left.presheaf.map (S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
        (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)))) =
      χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) := by
    rw [← CommRingCat.comp_apply, ← S.left.presheaf.map_comp,
      Subsingleton.elim ((S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op ≫ (homOfLE hS).op) (𝟙 (op ⊤)),
      S.left.presheaf.map_id]
    rfl
  refine Eq.trans ?_ (h''.trans hr)
  refine (congrArg (fun z => Scheme.Modules.Hom.app ℓ ⊤ z)
    (Scheme.Hom.pullbackSectionsLE_apply (g := S.hom) (M := i.conormal.obj)
      (U := i ⁻¹ᵁ W.1) (V := ⊤) (hV := hS) (s := σ))).trans ?_
  exact congrArg (fun k => k (S.hom.pullbackSections i.conormal.obj (i ⁻¹ᵁ W.1) σ))
    (ℓ.mapPresheaf.naturality (homOfLE hS).op)

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
