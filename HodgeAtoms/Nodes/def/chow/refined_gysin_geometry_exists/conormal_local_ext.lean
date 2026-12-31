module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_surj_module

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

theorem conormalComparison_ext_local {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (hi : Stack.IsClosedImmersion i)
    (c' : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    [AlgebraicGeometry.IsClosedImmersion c'.schemeMap] :
    let M := (relativeChartRestriction c'.source.object).obj (dmConormalModule i hX hF)
    let N := etaleModuleRealization c'.source.object.V c'.source.U c'.source.chart.hom
      c'.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c'.schemeMap)
    ∀ (e' : M ≅ N) (P : ∀ T : c'.site, M.val.obj (op T) → N.val.obj (op T)),
      (∀ {T₁ T₂ : c'.site} (f : T₁ ⟶ T₂) (z : M.val.obj (op T₂)),
        N.val.map f.op (P T₂ z) = P T₁ (M.val.map f.op z)) →
      (∀ T z n, IsDmConormalLocalPair c' T z n → e'.hom.val.app (op T) z = P T z) →
      ∀ (T : c'.site) (z : M.val.obj (op T)), e'.hom.val.app (op T) z = P T z := by
    intro M N e' P res loc T z
    obtain ⟨S, hS, H⟩ := exists_isDmConormalGraph_module c' hi T z
    refine N.isSheaf.isSeparated T S hS _ _ (fun U f hf => ?_)
    refine (PresheafOfModules.naturality_apply e'.hom.val f.op z).symm.trans
      (Eq.trans ?_ (res f z).symm)
    obtain ⟨n, hn⟩ := H f hf
    obtain ⟨R, hR, K⟩ := (isDmConormalGraph_iff c' U _ n).mp hn
    refine N.isSheaf.isSeparated U R hR _ _ (fun V k hk => ?_)
    refine (PresheafOfModules.naturality_apply e'.hom.val k.op (M.val.map f.op z)).symm.trans
      (Eq.trans ?_ (res k (M.val.map f.op z)).symm)

    exact loc V _ _ ((isDmConormalRelated_iff c' V _ _).mp (K k hk))

end HodgeAtoms.Stack
