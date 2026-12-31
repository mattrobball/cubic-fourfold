module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.marked_transition
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.push_sections
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.map_corrections
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Nodes.Concepts
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Naturality of two translated schematic markings from the global section
comparison, for a compatible change of the marked cotangent lines. -/
theorem markedLift_scheme_naturality {R : CommRingCat.{u}} {X Y Y' T T' : Scheme.{u}}
    (q : Y ⟶ Spec R) (a : Spec R ⟶ Y) (q' : Y' ⟶ X) (a' : X ⟶ Y')
    (f : X ⟶ Spec R) (φ : Y' ⟶ Y) (hq : φ ≫ q = q' ≫ f) (ha : a' ≫ φ = f ≫ a)
    (r : T ⟶ Spec R) (r' : T' ⟶ X) (w : T' ⟶ T) (hw : w ≫ r = r' ≫ f)
    {L : (Spec R).Modules} [L.IsQuasicoherent] {L' : X.Modules}
    (α : L ≅ gwMarkedSectionCotangentLine q a) (α' : L' ≅ gwMarkedSectionCotangentLine q' a')
    (u : (Scheme.Modules.pullback f).obj L ⟶ L')
    (hu : u ≫ α'.hom = (Scheme.Modules.pullback f).map α.hom ≫
      schemeSectionCotangentPullback q a q' a' f φ f hq ha)
    (D : L ⟶ (Scheme.Modules.pushforward r).obj (𝟙_ T.Modules))
    (D' : L' ⟶ (Scheme.Modules.pushforward r').obj (𝟙_ T'.Modules))
    (htop : ∀ s : Γ(L, ⊤), w.app ⊤ (D.app ⊤ s) =
      D'.app ⊤ (u.app ⊤ (f.pullbackSections L ⊤ s)))
    (t : T ⟶ Y) (t' : T' ⟶ Y')
    (ht : ∀ y : T, t y = (r ≫ a) y) (ht' : ∀ y : T', t' y = (r' ≫ a') y)
    (hD : ∀ (U : Y.Opens) (y : Γ(Y, U)),
      let dx := a.pullbackSections (HodgeAtoms.schemeDifferentialPair q).1 U
        ((HodgeAtoms.schemeDifferentialPair q).2.d y)
      ∃ h : r ⁻¹ᵁ (a ⁻¹ᵁ U) ≤ t ⁻¹ᵁ U,
        t.appLE U _ h y = (show Γ(T, r ⁻¹ᵁ (a ⁻¹ᵁ U)) from (r ≫ a).app U y) +
          (show Γ(T, r ⁻¹ᵁ (a ⁻¹ᵁ U)) from
            (eqToHom (gwMarkedSectionCotangentLine_eq q a).symm ≫ α.inv ≫ D).app _ dx))
    (hD' : ∀ (U : Y'.Opens) (y : Γ(Y', U)),
      let dx := a'.pullbackSections (HodgeAtoms.schemeDifferentialPair q').1 U
        ((HodgeAtoms.schemeDifferentialPair q').2.d y)
      ∃ h : r' ⁻¹ᵁ (a' ⁻¹ᵁ U) ≤ t' ⁻¹ᵁ U,
        t'.appLE U _ h y = (show Γ(T', r' ⁻¹ᵁ (a' ⁻¹ᵁ U)) from (r' ≫ a').app U y) +
          (show Γ(T', r' ⁻¹ᵁ (a' ⁻¹ᵁ U)) from
            (eqToHom (gwMarkedSectionCotangentLine_eq q' a').symm ≫ α'.inv ≫ D').app _ dx)) :
    t' ≫ φ = w ≫ t := by
  have hg : w ≫ r ≫ a = (r' ≫ a') ≫ φ := by
    rw [← Category.assoc, hw, Category.assoc, Category.assoc, ha]
  refine markedLift_map_of_corrections _ _ _ _ w φ hg ht ht' ?_
  intro V x
  obtain ⟨e, he⟩ := hD V x
  obtain ⟨e', he'⟩ := hD' (φ ⁻¹ᵁ V) (φ.app V x)
  let O := a ⁻¹ᵁ V
  let W := r' ⁻¹ᵁ (f ⁻¹ᵁ O)
  have eq : (w ≫ r) ⁻¹ᵁ O = W := by rw [hw]; rfl
  have h : f ⁻¹ᵁ O ≤ a' ⁻¹ᵁ (φ ⁻¹ᵁ V) := by
    change (f ≫ a) ⁻¹ᵁ V ≤ (a' ≫ φ) ⁻¹ᵁ V
    rw [ha]
  let l := eqToHom (gwMarkedSectionCotangentLine_eq q a).symm ≫ α.inv
  let l' := eqToHom (gwMarkedSectionCotangentLine_eq q' a').symm ≫ α'.inv
  let dx := a.pullbackSections (HodgeAtoms.schemeDifferentialPair q).1 V
    ((HodgeAtoms.schemeDifferentialPair q).2.d x)
  let dx' := a'.pullbackSections (HodgeAtoms.schemeDifferentialPair q').1 (φ ⁻¹ᵁ V)
    ((HodgeAtoms.schemeDifferentialPair q').2.d (φ.app V x))
  refine ⟨D.app O (l.app O dx), D'.app _ (l'.app _ dx'), e, e', he, he',
    W, eq.le, eq.ge, r'.preimage_mono h, ?_⟩
  have H := affinePushforwardSection_ext r r' f w hw L L' u D D' htop O (l.app O dx) eq.ge
  refine H.trans ?_
  have hd := markedCotangentTransition_d q a q' a' f φ f hq ha α α' u hu V x h
  dsimp only at hd
  erw [Scheme.Hom.pullbackSectionsLE_apply] at hd
  refine (congrArg (D'.app (f ⁻¹ᵁ O)) hd).trans ?_
  exact Scheme.Modules.Hom.naturality_apply (l' ≫ D') (homOfLE h) dx'

end HodgeAtoms.Stack
