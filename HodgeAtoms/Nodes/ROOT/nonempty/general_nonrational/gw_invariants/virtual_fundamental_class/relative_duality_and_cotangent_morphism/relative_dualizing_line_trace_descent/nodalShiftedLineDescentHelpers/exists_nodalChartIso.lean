module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.testCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTestIso_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLocalReading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLocalReading_map

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- Extend the atlas comparison to one arbitrary nodal chart. -/
theorem exists_nodalChartIso
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    {τ : NodalLineTransitions f} (A : NodalLineAtlas hX τ)
    (U : NodalSchemeChart f) :
    ∃ b : (P(E[U.toCurve,hX,DM[U.curve]])).obj A.line ≅ U.etaleLine, nodalChartAgrees A U b := by
  classical
  let L := (P(E[U.toCurve,hX,DM[U.curve]])).obj A.line
  let R := fun (T : Scheme.{u}) (k : T ⟶ U.curve)
      (ψ : (P(E[schemeStackMap k,DM[U.curve],DM[T]])).obj L ≅
        (P(E[schemeStackMap k,DM[U.curve],DM[T]])).obj U.etaleLine) =>
    ∃ (V : NodalSchemeChart f) (ha : IsAffine V.base)
      (he : IsRepresentableWith (HoldsViaSome @Etale) V.toBase)
      (l : T ⟶ V.curve) (e : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve,
        (schemeStackMap l).vcomp V.toCurve)),
      (etaleModuleCompIso U.toCurve (schemeStackMap k) hX DM[U.curve] DM[T]).hom.app A.line ≫
        ψ.hom ≫ (τ.trans U V T k l e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app A.line ≫ nodalLineAtTest hX A.line V (A.iso V ha he) l
  have uniq : ∀ T k a b, R T k a → R T k b → a = b := by
    rintro T k a b ⟨V,ha,he,l,e,h⟩ ⟨V',ha',he',l',e',h'⟩
    exact Iso.ext ((nodalLocalReading_iff A U k V' ha' he' l' e' V ha he l e b h' a.hom).mpr h)
  obtain ⟨W, v, hv, hc, stable, lift⟩ := nodalChartTestCover_points hS hf U.toCurve
  have localIso (i : U.curve) : ∃ a, R (W i) (v i) a := by
    obtain ⟨V,l,ha,he,⟨e⟩⟩ := lift i
    obtain ⟨a, h⟩ := nodalLocalReading A U (v i) V ha he l e
    exact ⟨a, V, ha, he, l, e, h⟩
  choose ψ hψ using localIso
  have H := schemeTestIso_glue L U.etaleLine R uniq (by
    rintro T k a ⟨V,ha,he,l,e,h⟩ Z q
    exact ⟨V, ha, he, q ≫ l, nodalTestRestrictCell U V q k l e,
      nodalLocalReading_map A U k V ha he l e a h Z q⟩) W v hv hc stable ψ hψ
  obtain ⟨b, hb⟩ := H
  refine ⟨b, ?_⟩
  apply nodalChartAgrees_intro
  intro V ha he T k l e d
  have hd : DM[T] = d := Subsingleton.elim _ _
  cases hd
  obtain ⟨a, h⟩ := nodalLocalReading A U k V ha he l e
  have h₀ := hb T k a ⟨V, ha, he, l, e, h⟩
  rw [nodalLineAtTest_def, Category.assoc, h₀]
  exact h

end HodgeAtoms
