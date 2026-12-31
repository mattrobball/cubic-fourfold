module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.pullback_curve_iso_descends
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.pullback_curve_iso_preserves_data
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.marked_map_pullback_iso_eq

/-! # An isomorphism of pulled-back marked maps over `Spec A` descends to a finitely generated subalgebra -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `A₀` be a finitely generated `R`-subalgebra of `A`, and let `η₀, η₁` be genus-zero marked
maps over `R`-schemes `T₀, T₁`, pulled back to `Spec A` along maps `φᵢ` that factor through
`hᵢ : Spec A₀ ⟶ Tᵢ`. Any isomorphism `θ : φ₀^* η₀ ≅ φ₁^* η₁` over `Spec A` is the pullback of an
isomorphism over `Spec A₁`, for a finitely generated `A₁` with `A₀ ≤ A₁`. -/
@[blueprint "def.stack_layer.users.degree_substack.marked_map_comparison_descends"]
theorem marked_map_comparison_descends
    (R : Type u) [CommRing R]
    (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of R)) [LocallyOfFiniteType sY]
    (n : ℕ) (A : Type u) [CommRing A] [Algebra R A]
    (A₀ : Subalgebra R A) (hA₀ : A₀.FG) :
    let U : Over (Spec (.of R)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    let V : Subalgebra R A → Over (Spec (.of R)) :=
      fun B => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)))
    let ι : ∀ B : Subalgebra R A, U ⟶ V B := fun B =>
      Over.homMk (Spec.map (CommRingCat.ofHom B.val.toRingHom))
        (by simp only [U, V, Over.mk_hom, ← Spec.map_comp]; rfl)
    ∀ (T₀ T₁ : Over (Spec (.of R)))
      (η₀ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T₀)))
      (η₁ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T₁)))
      (φ₀ : U ⟶ T₀) (φ₁ : U ⟶ T₁) (h₀ : V A₀ ⟶ T₀) (h₁ : V A₀ ⟶ T₁),
      ι A₀ ≫ h₀ = φ₀ → ι A₀ ≫ h₁ = φ₁ →
      ∀ θ : ((markedMapSlicePseudofunctor sY n).map φ₀.op.toLoc).toFunctor.obj η₀ ≅
          ((markedMapSlicePseudofunctor sY n).map φ₁.op.toLoc).toFunctor.obj η₁,
        ∃ (A₁ : Subalgebra R A) (_ : A₁.FG) (hle : A₀ ≤ A₁),
          let j : V A₁ ⟶ V A₀ :=
            Over.homMk (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom))
              (by simp only [V, Over.mk_hom, ← Spec.map_comp]; rfl)
          ∃ (p₀ : ι A₁ ≫ (j ≫ h₀) = φ₀) (p₁ : ι A₁ ≫ (j ≫ h₁) = φ₁)
            (ε : ((markedMapSlicePseudofunctor sY n).map (j ≫ h₀).op.toLoc).toFunctor.obj η₀ ≅
              ((markedMapSlicePseudofunctor sY n).map (j ≫ h₁).op.toLoc).toFunctor.obj η₁),
            have c₀ : (j ≫ h₀).op.toLoc ≫ (ι A₁).op.toLoc = (ι A₁ ≫ (j ≫ h₀)).op.toLoc := rfl
            have c₁ : (j ≫ h₁).op.toLoc ≫ (ι A₁).op.toLoc = (ι A₁ ≫ (j ≫ h₁)).op.toLoc := rfl
            ((markedMapSlicePseudofunctor sY n).map (ι A₁).op.toLoc).toFunctor.mapIso ε =
              asIso (((markedMapSlicePseudofunctor sY n).mapComp (j ≫ h₀).op.toLoc (ι A₁).op.toLoc).symm.hom.toNatTrans.app η₀) ≪≫
                eqToIso (congrArg (fun q => ((markedMapSlicePseudofunctor sY n).map q).toFunctor.obj η₀) c₀) ≪≫
                eqToIso (congrArg (fun (q : U ⟶ T₀) => ((markedMapSlicePseudofunctor sY n).map q.op.toLoc).toFunctor.obj η₀) p₀) ≪≫
                θ ≪≫
                eqToIso (congrArg (fun (q : U ⟶ T₁) => ((markedMapSlicePseudofunctor sY n).map q.op.toLoc).toFunctor.obj η₁) p₁).symm ≪≫
                eqToIso (congrArg (fun q => ((markedMapSlicePseudofunctor sY n).map q).toFunctor.obj η₁) c₁.symm) ≪≫
                asIso (((markedMapSlicePseudofunctor sY n).mapComp (j ≫ h₁).op.toLoc (ι A₁).op.toLoc).hom.toNatTrans.app η₁) := by
  intro U V ι T₀ T₁ η₀ η₁ φ₀ φ₁ h₀ h₁ e₀ e₁ θ
  let j {B C : Subalgebra R A} (h : B ≤ C) : V C ⟶ V B :=
    Over.homMk (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom))
      (by simp only [V, Over.mk_hom, ← Spec.map_comp]; rfl)
  have hj {B C : Subalgebra R A} (h : B ≤ C) : ι C ≫ j h = ι B := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom C.val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom) =
        Spec.map (CommRingCat.ofHom B.val.toRingHom)
    rw [← Spec.map_comp]
    rfl
  have p₀ {B : Subalgebra R A} (h : A₀ ≤ B) : ι B ≫ (j h ≫ h₀) = φ₀ := by
    rw [← Category.assoc, hj, e₀]
  have p₁ {B : Subalgebra R A} (h : A₀ ≤ B) : ι B ≫ (j h ≫ h₁) = φ₁ := by
    rw [← Category.assoc, hj, e₁]
  subst φ₀
  subst φ₁
  let J := {B : Subalgebra R A // B.FG}
  let : Nonempty J := ⟨⟨A₀, hA₀⟩⟩
  let : IsDirectedOrder J := ⟨fun B C =>
    ⟨⟨B.1 ⊔ C.1, B.2.sup C.2⟩, show B.1 ≤ B.1 ⊔ C.1 from le_sup_left,
      show C.1 ≤ B.1 ⊔ C.1 from le_sup_right⟩⟩
  let D : Jᵒᵖ ⥤ Scheme.{u} :=
    { obj := fun B => Spec (.of B.unop.1)
      map := fun f => Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (show _ ≤ _ from leOfHom f.unop)).toRingHom)
      map_id := fun B => (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_id _)
      map_comp := fun f g => (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_comp _ _) }
  let c : Cone D :=
    { pt := Spec (.of A)
      π :=
        { app := fun B => Spec.map (CommRingCat.ofHom B.unop.1.val.toRingHom)
          naturality := fun B C f => by
            dsimp [D]
            rw [Category.id_comp, ← Spec.map_comp]
            rfl } }
  obtain ⟨hc⟩ : Nonempty (IsLimit c) := spec_isLimit_fg_subalgebras R A
  let : ∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f) := fun f =>
    inferInstanceAs (IsAffineHom (Spec.map _))
  let (i : Jᵒᵖ) : CompactSpace (D.obj i) := inferInstanceAs (CompactSpace (Spec _))
  let (i : Jᵒᵖ) : QuasiSeparatedSpace (D.obj i) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec _))
  let i : Jᵒᵖ := op ⟨A₀, hA₀⟩
  let F₀ : PrestableMap (pullback.snd sY T₀.hom) n := η₀.of.obj
  let F₁ : PrestableMap (pullback.snd sY T₁.hom) n := η₁.of.obj
  let P₀ := F₀.curve
  let P₁ := F₁.curve
  let θ' := θ.hom.iso.hom.hom
  have hθ : IsIso θ' := by
    change IsIso ((ObjectProperty.ι _).mapIso θ.hom.iso).hom
    infer_instance
  let e : pullback P₀.toBase (c.π.app i ≫ h₀.left) ≅
      pullback P₁.toBase (c.π.app i ≫ h₁.left) :=
    @asIso _ _ _ _ θ'.curve.hom ((PrestableMap.isIso_iff_isIso_hom θ').mp hθ)
  have he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := θ'.curve.hom_comp_toBase
  obtain ⟨k, t, b, hb, hbπ⟩ :=
    pullback_curve_iso_descends hc i P₀.toBase P₁.toBase h₀.left h₁.left e he
  have mapProj {B T : Over (Spec (.of R))} (a : B ⟶ T)
      (η : MarkedMapObject sY T.hom n) :
      ((markedMapPull sY n a).obj η).of.obj.map ≫ pullback.fst sY B.hom =
        pullback.fst η.of.obj.curve.toBase a.left ≫ η.of.obj.map ≫ pullback.fst sY T.hom := by
    change ((η.of.obj.pullback a.left).map ≫
      pullback.map (pullback.snd sY T.hom) a.left sY B.hom
        (pullback.fst sY T.hom) (𝟙 _) T.hom (by simp [pullback.condition]) (by simp)) ≫ _ = _
    simp only [Category.assoc, pullback.map, pullback.lift_fst,
      PrestableMap.pullback_map_fst_assoc]
    exact Category.assoc _ _ _
  let m₀ : P₀.total ⟶ Y := F₀.map ≫ pullback.fst sY T₀.hom
  let m₁ : P₁.total ⟶ Y := F₁.map ≫ pullback.fst sY T₁.hom
  have hm₀ : m₀ ≫ sY = P₀.toBase ≫ T₀.hom := by
    simp only [m₀, Category.assoc, pullback.condition, F₀.w_assoc, P₀]
  have hm₁ : m₁ ≫ sY = P₁.toBase ≫ T₁.hom := by
    simp only [m₁, Category.assoc, pullback.condition, F₁.w_assoc, P₁]
  have hMark (v : Fin n) :
      (P₀.pullback (c.π.app i ≫ h₀.left)).marking v ≫ e.hom ≫ pullback.fst _ _ =
        c.π.app i ≫ h₁.left ≫ P₁.marking v := by
    calc
      _ = (P₁.pullback (c.π.app i ≫ h₁.left)).marking v ≫ pullback.fst _ _ :=
        θ'.curve.marking_comp_hom_assoc v _
      _ = _ := (P₁.pullback_marking_fst _ v).trans (Category.assoc _ _ _)
  have hMap : e.hom ≫ pullback.fst _ _ ≫ m₁ = pullback.fst _ _ ≫ m₀ := by
    have left := congrArg (fun q => θ'.curve.hom ≫ q) (mapProj (ι A₀ ≫ h₁) η₁)
    have middle := θ'.hom_comp_map_assoc (pullback.fst sY U.hom)
    exact left.symm.trans (middle.trans (mapProj (ι A₀ ≫ h₀) η₀))
  obtain ⟨l, f, d, hd, hdMark, hdMap, hdπ, _⟩ :=
    pullback_curve_iso_preserves_data hc i sY (V A₀).hom T₀.hom T₁.hom P₀ P₁ h₀.left h₁.left
      (Over.w h₀) (Over.w h₁) m₀ m₁ hm₀ hm₁ k t b hb
      (fun v => (congrArg (fun q => (P₀.pullback (c.π.app i ≫ h₀.left)).marking v ≫ q)
          hbπ).trans (hMark v))
      (by
        have eq := congrArg (fun q => q ≫ m₁) hbπ
        simp only [Category.assoc] at eq
        exact eq.trans hMap)
  let A₁ := l.unop.1
  let hle : A₀ ≤ A₁ := leOfHom (f ≫ t).unop
  let a₀ := j hle ≫ h₀
  let a₁ := j hle ≫ h₁
  let G₀ := (markedMapPull sY n a₀).obj η₀
  let G₁ := (markedMapPull sY n a₁).obj η₁
  let γ : G₀.of.obj.curve ≅ G₁.of.obj.curve :=
    PointedPrestableFamily.isoMk d hd hdMark
  have hγ : γ.hom.hom ≫ G₁.of.obj.map = G₀.of.obj.map := by
    apply pullback.hom_ext
    · change (γ.hom.hom ≫ ((markedMapPull sY n a₁).obj η₁).of.obj.map) ≫ _ =
        ((markedMapPull sY n a₀).obj η₀).of.obj.map ≫ _
      rw [Category.assoc, mapProj a₁ η₁, mapProj a₀ η₀]
      have hγhom : γ.hom.hom = d.hom := PointedPrestableFamily.isoMk_hom_hom d hd hdMark
      rw [hγhom]
      exact hdMap
    · simp
  let ε : G₀ ≅ G₁ := Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk γ hγ))
  refine ⟨A₁, l.unop.2, hle, p₀ hle, p₁ hle, ε, ?_⟩
  refine marked_map_pullback_iso_eq sY n (ι A₁) a₀ a₁ (ι A₀ ≫ h₀) (ι A₀ ≫ h₁)
    (p₀ hle) (p₁ hle) η₀ η₁ ε θ ?_
  have hε : ε.hom.iso.hom.hom.curve.hom = d.hom := by
    dsimp only [ε]
    rw [Core.isoMk_hom_iso]
    erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    exact PointedPrestableFamily.isoMk_hom_hom d hd hdMark
  dsimp only
  rw [hε]
  exact hdπ.trans hbπ

end HodgeAtoms.Stack
