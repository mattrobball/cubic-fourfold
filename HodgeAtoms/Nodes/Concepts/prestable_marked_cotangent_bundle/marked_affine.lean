module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.ideal_inclusion
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.retraction_formula
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.affine_sections

public noncomputable section

open TauCeti.AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Nodes.Concepts
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- On a schematic presentation over an affine test, maps from the carrier
represent lifts. Their corrections on functions are determined by a sheaf map
whose global values are the given coefficients in the square-zero summand. -/
theorem markedLift_affine_equiv {X : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule X) {R : CommRingCat.{u}}
    (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (N : ModuleCat.{u} R)
    {n : ℕ} (C : MarkedCurveFamily (Spec R) n) (i : Fin n)
    {Y : Scheme.{u}} (q : Y ⟶ Spec R) (a : Spec R ⟶ Y) (ha : a ≫ q = 𝟙 _)
    (e : C.space.left.obj ≅ yoneda.obj Y)
    (hb : e.hom ≫ yoneda.map q = C.space.hom.hom)
    (hm : yoneda.map a ≫ e.inv = (C.marking i).hom) :
    letI : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    let A := CommRingCat.of (TrivSqZeroExt R N)
    let r := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
    let z : X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
    let S := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op z))
    let M := (L.pullback z).obj
    ∀ α : M ≅ gwMarkedSectionCotangentLine q a,
      ∃ E : (S ⟶ N) ≃ markedCurveInfinitesimalLifts C i N, ∀ ω,
        ∃ D : M ⟶ (Scheme.Modules.pushforward r).obj (𝟙_ (Spec A).Modules),
          (∀ s, (Scheme.ΓSpecIso A).hom (D.app ⊤ s) = TrivSqZeroExt.inr (ω
            ((L.pullbackIso z).inv.app (op (Over.mk (𝟙 z)))
              (((Scheme.Modules.pullbackId z.base).inv.app M).val.app (op ⊤) s)))) ∧
          ∀ (U : Y.Opens) (y : Γ(Y, U)),
            let dx := a.pullbackSections (HodgeAtoms.schemeDifferentialPair q).1 U
              ((HodgeAtoms.schemeDifferentialPair q).2.d y)
            let t := e.hom.app (op (Spec A)) (E ω).val
            ∃ h : r ⁻¹ᵁ (a ⁻¹ᵁ U) ≤ t ⁻¹ᵁ U,
              t.appLE U _ h y = (show Γ(Spec A, r ⁻¹ᵁ (a ⁻¹ᵁ U)) from (r ≫ a).app U y) +
                (show Γ(Spec A, r ⁻¹ᵁ (a ⁻¹ᵁ U)) from
                  (eqToHom (gwMarkedSectionCotangentLine_eq q a).symm ≫ α.inv ≫ D).app _ dx) := by
  intro A r z S M α
  let : Module (MulOpposite R) N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let k := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom)
  obtain ⟨hk, hr, β, b, hb', htop⟩ := markedSplitIdealInclusion R N
  obtain ⟨F, hF⟩ := stackFiniteLocallyFree_affineHom L x N
  obtain ⟨G, hG⟩ := markedCurveInfinitesimalLifts_tilde C i N q a ha e hb hm β
  refine ⟨(F.trans (Iso.homCongr α (Iso.refl _))).trans G, fun ω => ?_⟩
  let j := β.inv ≫ b.hom ≫ (Scheme.Modules.pushforward r).map k.ker.sheafι
  refine ⟨F ω ≫ j, fun s => ?_, ?_⟩
  · change (Scheme.ΓSpecIso A).hom (j.app ⊤ ((F ω).app ⊤ s)) = _
    rw [hF]
    exact htop _
  · have He : ((F.trans (Iso.homCongr α (Iso.refl _))).trans G) ω =
        G (α.inv ≫ F ω) := by
      change G (α.inv ≫ F ω ≫ 𝟙 _) = _
      rw [Category.comp_id]
    rw [He]
    exact liftPerturbation_retraction q k r hk hr a _ _ (hG (α.inv ≫ F ω)) b hb'

end HodgeAtoms.Stack
