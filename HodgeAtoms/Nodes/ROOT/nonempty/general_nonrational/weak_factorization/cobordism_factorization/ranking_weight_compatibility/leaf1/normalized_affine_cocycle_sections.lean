module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Oka.AlgebraicGeometry.Modules.CocycleTwist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.pullback_cocycle_transport

open AlgebraicGeometry CategoryTheory
open Opposite

public section

namespace HodgeAtoms

/-- The cocycle law of a linearization read on pulled-back sections. Let
`a, q : Y ⟶ X` and `m, b, r : T ⟶ Y` satisfy the three compatibilities of
the cocycle, let `φ : a^*E ≅ q^*E` satisfy the cocycle equation, and assume
`a = q`. Put `Λ = (a = q)^* ⁻¹ ≫ φ`. For a section `s` of `E` over `U` and
an open `W` of `T` inside the `m`- and `b`-preimages of `q ⁻¹ U`, the
`m`-pullback of `Λ (q^* s)`, identified along `m ≫ q = r ≫ q`, equals the
`b`-pullback of `Λ (q^* s)` followed by the identification along
`b ≫ q = r ≫ q` and the `r`-pullback of `Λ`. -/
@[blueprint "normalized_affine_cocycle_sections"]
theorem normalizedAffineCocycleSections
    {X Y T : Scheme} {a q : Y ⟶ X} {m b r : T ⟶ Y}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    {E : X.Modules}
    (φ : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E)
    (hcocycle : (Scheme.Modules.pullbackComp m a).inv.app E ≫
        (Scheme.Modules.pullback m).map φ.hom ≫
        (Scheme.Modules.pullbackComp m q).hom.app E ≫
        (Scheme.Modules.pullbackCongr hmq).hom.app E =
      (Scheme.Modules.pullbackCongr hma).hom.app E ≫
        (Scheme.Modules.pullbackComp b a).inv.app E ≫
        (Scheme.Modules.pullback b).map φ.hom ≫
        (Scheme.Modules.pullbackComp b q).hom.app E ≫
        (Scheme.Modules.pullbackCongr hbq).hom.app E ≫
        (Scheme.Modules.pullbackComp r a).inv.app E ≫
        (Scheme.Modules.pullback r).map φ.hom ≫
        (Scheme.Modules.pullbackComp r q).hom.app E)
    (ha : a = q) (hqma : m ≫ q = b ≫ q) (hqrb : b ≫ q = r ≫ q)
    (U : X.Opens) (W : T.Opens) (hWm : W ≤ m ⁻¹ᵁ (q ⁻¹ᵁ U))
    (hWb : W ≤ b ⁻¹ᵁ (q ⁻¹ᵁ U)) (s : Γ(E, U)) :
    ((Scheme.Modules.pullbackCongr hmq).hom.app E).app W
      (((Scheme.Modules.pullbackComp m q).hom.app E).app W
        (m.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWm
          (((Scheme.Modules.pullbackCongr ha).inv.app E ≫ φ.hom).app (q ⁻¹ᵁ U)
            (q.pullbackSections E U s)))) =
    ((Scheme.Modules.pullbackCongr hqrb).hom.app E ≫
        (Scheme.Modules.pullbackComp r q).inv.app E ≫
        (Scheme.Modules.pullback r).map
          ((Scheme.Modules.pullbackCongr ha).inv.app E ≫ φ.hom) ≫
        (Scheme.Modules.pullbackComp r q).hom.app E).app W
      (((Scheme.Modules.pullbackComp b q).hom.app E).app W
        (b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWb
          (((Scheme.Modules.pullbackCongr ha).inv.app E ≫ φ.hom).app (q ⁻¹ᵁ U)
            (q.pullbackSections E U s)))) := by
  have hT := pullbackCocycleTransport ha φ hma hbq hmq hqma hqrb hcocycle
  generalize hΛ : (Scheme.Modules.pullbackCongr ha).inv.app E ≫ φ.hom = Λ at hT ⊢
  have hself : q.pullbackSectionsLE E U (q ⁻¹ᵁ U) le_rfl s = q.pullbackSections E U s :=
    Scheme.Hom.pullbackSectionsLE_self q E U s
  have eM : ((Scheme.Modules.pullbackComp m q).inv.app E).app W
      ((m ≫ q).pullbackSectionsLE E U W hWm s) =
      m.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWm
        (q.pullbackSectionsLE E U (q ⁻¹ᵁ U) le_rfl s) :=
    Scheme.Hom.pullbackSectionsLE_comp q E U m (q ⁻¹ᵁ U) le_rfl hWm s
  have eC : ((Scheme.Modules.pullbackCongr hqma).hom.app E).app W
      ((m ≫ q).pullbackSectionsLE E U W hWm s) =
      (b ≫ q).pullbackSectionsLE E U W hWb s :=
    Scheme.Hom.pullbackSectionsLE_congr (m ≫ q) E U W hWm hqma s
  have eB : ((Scheme.Modules.pullbackComp b q).inv.app E).app W
      ((b ≫ q).pullbackSectionsLE E U W hWb s) =
      b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWb
        (q.pullbackSectionsLE E U (q ⁻¹ᵁ U) le_rfl s) :=
    Scheme.Hom.pullbackSectionsLE_comp q E U b (q ⁻¹ᵁ U) le_rfl hWb s
  have nM : ((Scheme.Modules.pullback m).map Λ).app W
      (((Scheme.Modules.pullbackComp m q).inv.app E).app W
        ((m ≫ q).pullbackSectionsLE E U W hWm s)) =
      m.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWm
        (Λ.app (q ⁻¹ᵁ U) (q.pullbackSections E U s)) :=
    (congrArg (fun y => ((Scheme.Modules.pullback m).map Λ).app W y) eM).trans
      ((Scheme.Hom.pullbackSectionsLE_naturality m ((Scheme.Modules.pullback q).obj E)
        (q ⁻¹ᵁ U) W hWm Λ (q.pullbackSectionsLE E U (q ⁻¹ᵁ U) le_rfl s)).trans
        (congrArg (fun t => m.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E)
          (q ⁻¹ᵁ U) W hWm (Λ.app (q ⁻¹ᵁ U) t)) hself))
  have nB : ((Scheme.Modules.pullback b).map Λ).app W
      (((Scheme.Modules.pullbackComp b q).inv.app E).app W
        (((Scheme.Modules.pullbackCongr hqma).hom.app E).app W
          ((m ≫ q).pullbackSectionsLE E U W hWm s))) =
      b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWb
        (Λ.app (q ⁻¹ᵁ U) (q.pullbackSections E U s)) :=
    (congrArg (fun y => ((Scheme.Modules.pullback b).map Λ).app W
      (((Scheme.Modules.pullbackComp b q).inv.app E).app W y)) eC).trans
      ((congrArg (fun y => ((Scheme.Modules.pullback b).map Λ).app W y) eB).trans
        ((Scheme.Hom.pullbackSectionsLE_naturality b ((Scheme.Modules.pullback q).obj E)
          (q ⁻¹ᵁ U) W hWb Λ (q.pullbackSectionsLE E U (q ⁻¹ᵁ U) le_rfl s)).trans
          (congrArg (fun t => b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E)
            (q ⁻¹ᵁ U) W hWb (Λ.app (q ⁻¹ᵁ U) t)) hself)))
  have hL := (Scheme.Modules.Hom.comp_app_apply _ _ W
      ((m ≫ q).pullbackSectionsLE E U W hWm s)).trans
    ((Scheme.Modules.Hom.comp_app_apply _ _ W _).trans
      ((Scheme.Modules.Hom.comp_app_apply _ _ W _).trans
        (congrArg (fun y => ((Scheme.Modules.pullbackCongr hmq).hom.app E).app W
          (((Scheme.Modules.pullbackComp m q).hom.app E).app W y)) nM)))
  have hR := (Scheme.Modules.Hom.comp_app_apply _ _ W
      ((m ≫ q).pullbackSectionsLE E U W hWm s)).trans
    ((Scheme.Modules.Hom.comp_app_apply _ _ W _).trans
      ((Scheme.Modules.Hom.comp_app_apply _ _ W _).trans
        ((Scheme.Modules.Hom.comp_app_apply _ _ W _).trans
          (congrArg (fun y => ((Scheme.Modules.pullbackCongr hqrb).hom.app E ≫
            (Scheme.Modules.pullbackComp r q).inv.app E ≫
            (Scheme.Modules.pullback r).map Λ ≫
            (Scheme.Modules.pullbackComp r q).hom.app E).app W
              (((Scheme.Modules.pullbackComp b q).hom.app E).app W y)) nB))))
  exact hL.symm.trans ((congrArg (fun f => f.app W
    ((m ≫ q).pullbackSectionsLE E U W hWm s)) hT).trans hR)

end HodgeAtoms
