module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.marked_affine
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.lift_points
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.global_map
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.scheme_naturality

public noncomputable section

open TauCeti.AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Nodes.Concepts
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Normalized lifts in two schematic charts are compatible for any map of
split extensions respecting the splittings and the specified coefficients. -/
theorem markedLift_chart_map {X : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule X) {R A : CommRingCat.{u}}
    (f : R ⟶ A) (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩)
    (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
    (t : (⟨Spec A, x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R, y⟩)
    (ht : t.base = Spec.map f)
    {n : ℕ} (C : MarkedCurveFamily (Spec R) n) (C' : MarkedCurveFamily (Spec A) n) (i : Fin n)
    {Y Y' : Scheme.{u}} (q : Y ⟶ Spec R) (a : Spec R ⟶ Y)
    (q' : Y' ⟶ Spec A) (a' : Spec A ⟶ Y')
    (e : C.space.left.obj ≅ yoneda.obj Y) (e' : C'.space.left.obj ≅ yoneda.obj Y')
    (hm : yoneda.map a ≫ e.inv = (C.marking i).hom)
    (hm' : yoneda.map a' ≫ e'.inv = (C'.marking i).hom)
    (p : C'.space.left.obj ⟶ C.space.left.obj) (φ : Y' ⟶ Y)
    (hp : e'.hom ≫ yoneda.map φ = p ≫ e.hom)
    (hq : φ ≫ q = q' ≫ t.base) (ha : a' ≫ φ = t.base ≫ a)
    (N : ModuleCat.{u} R) (P : ModuleCat.{u} A) :
    letI {B : CommRingCat.{u}} (M : ModuleCat.{u} B) : Module (MulOpposite B) M :=
      Module.compHom M (RingEquiv.toOpposite B).symm.toRingHom
    letI {B : CommRingCat.{u}} (M : ModuleCat.{u} B) : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
    let z : X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, y⟩
    let z' : X.toSchPseudofunctor.CoGrothendieck := ⟨Spec A, x⟩
    let B := CommRingCat.of (TrivSqZeroExt R N)
    let B' := CommRingCat.of (TrivSqZeroExt A P)
    let r := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
    let r' := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom A P))
    let M := (L.pullback z).obj
    let M' := (L.pullback z').obj
    ∀ (α : M ≅ gwMarkedSectionCotangentLine q a) (α' : M' ≅ gwMarkedSectionCotangentLine q' a'),
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.base (L.pullback z)).symm ≫
          (stackFiniteLocallyFree_trans L t).hom.hom ≫ α'.hom =
        (Scheme.Modules.pullback t.base).map α.hom ≫
          schemeSectionCotangentPullback q a q' a' t.base φ t.base hq ha →
      ∀ (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
        (∀ v, g (TrivSqZeroExt.inl v) = TrivSqZeroExt.inl (f v)) →
        (∀ v, (g (TrivSqZeroExt.inr v)).fst = 0) →
      ∀ (ω : (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
          (L.carrier.val.obj (op z)) ⟶ N)
        (ω' : (ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom).obj
          (L.carrier.val.obj (op z')) ⟶ P),
        (∀ b, ω' (L.carrier.val.map t.op b) = (g (TrivSqZeroExt.inr (ω b))).snd) →
      ∀ (v : markedCurveInfinitesimalLifts C i N) (v' : markedCurveInfinitesimalLifts C' i P),
      (∃ D : M ⟶ (Scheme.Modules.pushforward r).obj (𝟙_ (Spec B).Modules),
        (∀ s, (Scheme.ΓSpecIso B).hom (D.app ⊤ s) = TrivSqZeroExt.inr (ω
          ((L.pullbackIso z).inv.app (op (Over.mk (𝟙 z)))
            (((Scheme.Modules.pullbackId z.base).inv.app M).val.app (op ⊤) s)))) ∧
        ∀ (U : Y.Opens) (b : Γ(Y, U)),
          let dx := a.pullbackSections (HodgeAtoms.schemeDifferentialPair q).1 U
            ((HodgeAtoms.schemeDifferentialPair q).2.d b)
          let l := e.hom.app (op (Spec B)) v.val
          ∃ h : r ⁻¹ᵁ (a ⁻¹ᵁ U) ≤ l ⁻¹ᵁ U,
            l.appLE U _ h b = (show Γ(Spec B, r ⁻¹ᵁ (a ⁻¹ᵁ U)) from (r ≫ a).app U b) +
              (show Γ(Spec B, r ⁻¹ᵁ (a ⁻¹ᵁ U)) from
                (eqToHom (gwMarkedSectionCotangentLine_eq q a).symm ≫ α.inv ≫ D).app _ dx)) →
      (∃ D : M' ⟶ (Scheme.Modules.pushforward r').obj (𝟙_ (Spec B').Modules),
        (∀ s, (Scheme.ΓSpecIso B').hom (D.app ⊤ s) = TrivSqZeroExt.inr (ω'
          ((L.pullbackIso z').inv.app (op (Over.mk (𝟙 z')))
            (((Scheme.Modules.pullbackId z'.base).inv.app M').val.app (op ⊤) s)))) ∧
        ∀ (U : Y'.Opens) (b : Γ(Y', U)),
          let dx := a'.pullbackSections (HodgeAtoms.schemeDifferentialPair q').1 U
            ((HodgeAtoms.schemeDifferentialPair q').2.d b)
          let l := e'.hom.app (op (Spec B')) v'.val
          ∃ h : r' ⁻¹ᵁ (a' ⁻¹ᵁ U) ≤ l ⁻¹ᵁ U,
            l.appLE U _ h b = (show Γ(Spec B', r' ⁻¹ᵁ (a' ⁻¹ᵁ U)) from (r' ≫ a').app U b) +
              (show Γ(Spec B', r' ⁻¹ᵁ (a' ⁻¹ᵁ U)) from
                (eqToHom (gwMarkedSectionCotangentLine_eq q' a').symm ≫ α'.inv ≫ D).app _ dx)) →
      p.app (op (Spec B')) v'.val = C.space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op v.val := by
  intro z z' B B' r r' M M' α α' hu g hg hg' ω ω' hω v v' hv hv'
  obtain ⟨D, hD, h⟩ := hv
  obtain ⟨D', hD', h'⟩ := hv'
  let {B : CommRingCat.{u}} (M : ModuleCat.{u} B) : Module (MulOpposite B) M :=
    Module.compHom M (RingEquiv.toOpposite B).symm.toRingHom
  let {B : CommRingCat.{u}} (M : ModuleCat.{u} B) : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
  let w := Spec.map (CommRingCat.ofHom g)
  have hw : w ≫ r = r' ≫ t.base := by
    rw [ht]
    dsimp only [w, r, r']
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext hg)
  have htop := markedLift_global_map L t (CommRingCat.ofHom g) r r'
    (fun s => TrivSqZeroExt.inr (ω s)) (fun s => TrivSqZeroExt.inr (ω' s))
    (fun s => TrivSqZeroExt.ext (hg' _) (hω s).symm) D D' hD hD'
  have : M.IsLocallyFree := (L.pullback z).property.1
  let u := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.base (L.pullback z)).symm ≫
    (stackFiniteLocallyFree_trans L t).hom.hom
  have H := markedLift_scheme_naturality q a q' a' t.base φ hq ha r r' w hw α α' u
    ((Category.assoc _ _ _).trans hu) D D' htop _ _
    (markedLift_chart_points C i N a e hm v) (markedLift_chart_points C' i P a' e' hm' v') h h'
  apply (e.app (op (Spec B'))).toEquiv.injective
  have hp' := congrArg (fun l => l.app (op (Spec B')) v'.val) hp
  exact hp'.symm.trans (H.trans (congrArg (fun l => l v.val) (e.hom.naturality w.op)).symm)

end HodgeAtoms.Stack
