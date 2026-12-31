module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.families_total_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_transfer_mark
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso

/-!
# Chart points from a presentation over a slice

A presentation of the curves with a point over the slice over `S` is carried to the stacks on all
schemes along equivalences of total categories.
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

section Over
variable {D E B : Type*} [Category* D] [Category* E] [Category* B] {q : E ⥤ B}

/-- The inverse of an isomorphism over the base. -/
private theorem over_symm {x y : E} {l : B} (ε : x ≅ y) (b : q.obj x ≅ l) (b' : q.obj y ≅ l)
    (h : q.map ε.hom = b.hom ≫ b'.inv) : q.map ε.inv = b'.hom ≫ b.inv := by
  rw [← cancel_epi (q.map ε.hom), ← q.map_comp, Iso.hom_inv_id, q.map_id, h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- The composite of arrows over the base. -/
private theorem over_trans {x y z : E} {l : B} {f : x ⟶ y} {g : y ⟶ z} (b : q.obj x ≅ l)
    (b' : q.obj y ≅ l) (b'' : q.obj z ≅ l) (h : q.map f = b.hom ≫ b'.inv)
    (h' : q.map g = b'.hom ≫ b''.inv) : q.map (f ≫ g) = b.hom ≫ b''.inv := by
  rw [q.map_comp, h, h']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- A natural map to the identity which is vertical on the image of an essentially surjective
functor is vertical. -/
private theorem vertical_of_essSurj {A : D ⥤ E} [A.EssSurj] {T : E ⥤ E} (κ : T ⟶ 𝟭 E)
    (r : T ⋙ q ≅ q) (h : ∀ d, q.map (κ.app (A.obj d)) = r.hom.app (A.obj d)) (z : E) :
    q.map (κ.app z) = r.hom.app z := by
  let u := A.objObjPreimageIso z
  have h1 : q.map (T.map u.hom) ≫ q.map (κ.app z) = q.map (κ.app _) ≫ q.map u.hom := by
    rw [← q.map_comp, ← q.map_comp]
    exact congrArg q.map (κ.naturality u.hom)
  have h2 : q.map (T.map u.hom) ≫ r.hom.app z = r.hom.app _ ≫ q.map u.hom := r.hom.naturality u.hom
  rw [h, ← h2] at h1
  exact (cancel_epi _).1 h1
end Over

section Total
variable {D E E' B : Type*} [Category* D] [Category* E] [Category* E'] [Category* B]
  {W : Type*} [Category* W] {Y : B ⥤ W} {q : E ⥤ B} {q' : E' ⥤ B} {Φ : E ⥤ W} {Φ' : E' ⥤ W}
  {K K' : D ⥤ E} {R R' : D ⥤ E'}

/-- Compatibility of a composite comparison of total spaces with the structure maps. -/
private theorem total_base (p : Φ ⟶ q ⋙ Y) (p' : Φ' ⟶ q' ⋙ Y) (w₁ : K ⟶ K')
    (w₂ : K' ⋙ Φ ⟶ R ⋙ Φ') (w₃ : R ⟶ R') {x : D} {b : q.obj (K.obj x) ⟶ q'.obj (R'.obj x)}
    {b' : q.obj (K'.obj x) ⟶ q'.obj (R.obj x)}
    (h₂ : p.app (K'.obj x) ≫ Y.map b' = w₂.app x ≫ p'.app (R.obj x))
    (h : q.map (w₁.app x) ≫ b' ≫ q'.map (w₃.app x) = b) :
    p.app (K.obj x) ≫ Y.map b =
      (Φ.map (w₁.app x) ≫ w₂.app x ≫ Φ'.map (w₃.app x)) ≫ p'.app (R'.obj x) := by
  have n1 : Φ.map (w₁.app x) ≫ p.app (K'.obj x) = p.app (K.obj x) ≫ Y.map (q.map (w₁.app x)) :=
    p.naturality _
  have n3 : Φ'.map (w₃.app x) ≫ p'.app (R'.obj x) =
      p'.app (R.obj x) ≫ Y.map (q'.map (w₃.app x)) := p'.naturality _
  simp only [Category.assoc]
  rw [n3, ← reassoc_of% h₂, reassoc_of% n1, ← h, Y.map_comp, Y.map_comp]

/-- Compatibility of a composite comparison of total spaces with sections. -/
private theorem total_mark (m : q ⋙ Y ⟶ Φ) (m' : q' ⋙ Y ⟶ Φ') (w₁ : K ⟶ K')
    (w₂ : K' ⋙ Φ ⟶ R ⋙ Φ') (w₃ : R ⟶ R') {x : D} {b : q.obj (K.obj x) ⟶ q'.obj (R'.obj x)}
    {b' : q.obj (K'.obj x) ⟶ q'.obj (R.obj x)}
    (h₂ : m.app (K'.obj x) ≫ w₂.app x = Y.map b' ≫ m'.app (R.obj x))
    (h : q.map (w₁.app x) ≫ b' ≫ q'.map (w₃.app x) = b) :
    m.app (K.obj x) ≫ Φ.map (w₁.app x) ≫ w₂.app x ≫ Φ'.map (w₃.app x) =
      Y.map b ≫ m'.app (R'.obj x) := by
  have n1 : Y.map (q.map (w₁.app x)) ≫ m.app (K'.obj x) = m.app (K.obj x) ≫ Φ.map (w₁.app x) :=
    m.naturality _
  have n3 : Y.map (q'.map (w₃.app x)) ≫ m'.app (R'.obj x) =
      m'.app (R.obj x) ≫ Φ'.map (w₃.app x) := m'.naturality _
  rw [← reassoc_of% n1, reassoc_of% h₂, ← n3, ← h, Y.map_comp, Y.map_comp]
  simp only [Category.assoc]
end Total

section Slice
variable {S : Scheme.{0}} {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} {X U : SchPseudofunctor.{0}}
  {j : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X}
  {jM : M₀.comp catULift.{1} ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})}
  {jU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (U.comp catULift.{1})}

/-- A transformation which is locally the lift of one isomorphic to `j` has the total functor
of `j`. -/
theorem exists_slice_lift_iso {i : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X}
    (e : ∀ T, jM.app T ≅ (liftStrongTrans.{1} i).app T)
    (he : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (M₀.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} i).naturality f).hom =
        (jM.naturality f).hom ≫ (e a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})).map f)
    (k : i ≅ j) :
    ∃ a : sliceTotal jM ≅ sliceTotalDown j,
      ∀ x, (Pseudofunctor.CoGrothendieck.forget X).map (a.hom.app x) =
        ((sliceTotalBase jM).app x).hom ≫ ((sliceTotalDownBase j).app x).inv := by
  obtain ⟨a₁, ha₁⟩ := exists_sliceTotal_iso_down i jM e he
  obtain ⟨a₂, ha₂⟩ := exists_sliceTotalDown_iso k
  exact ⟨a₁ ≪≫ a₂, fun x => over_trans (q := Pseudofunctor.CoGrothendieck.forget X)
    (x := (sliceTotal jM).obj x) (y := (sliceTotalDown i).obj x) ((sliceTotalBase jM).app x)
    ((sliceTotalDownBase i).app x) ((sliceTotalDownBase j).app x) (ha₁ x) (ha₂ x)⟩

/-- The projection over all schemes restricts to the projection over the slice. -/
theorem exists_slice_projection_iso (π₀ : U₀ ⟶ M₀.comp catULift.{1}) (π : U ⟶ X)
    (a : sliceTotal jM ≅ sliceTotalDown j)
    (ha : ∀ x, (Pseudofunctor.CoGrothendieck.forget X).map (a.hom.app x) =
      ((sliceTotalBase jM).app x).hom ≫ ((sliceTotalDownBase j).app x).inv)
    (hπ : jU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} π) ≅
      π₀ ≫ jM) :
    ∃ θ : sliceTotal jU ⋙ Pseudofunctor.CoGrothendieck.map π ≅
        Pseudofunctor.CoGrothendieck.map π₀ ⋙ sliceTotalDown j,
      ∀ x, (Pseudofunctor.CoGrothendieck.forget X).map (θ.hom.app x) =
        ((sliceTotalBase jU).app x).hom ≫
          ((sliceTotalDownBase j).app ((Pseudofunctor.CoGrothendieck.map π₀).obj x)).inv := by
  obtain ⟨t₁, ht₁⟩ := exists_sliceTotal_whisker (Y := X) jU π
  obtain ⟨t₂, ht₂⟩ := exists_sliceTotal_iso (X := X) hπ
  obtain ⟨t₃, ht₃⟩ := exists_sliceTotal_comp (X := X) π₀ jM
  let b₁ := sliceTotalBase (X := X)
    (jU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} π))
  refine ⟨t₁.symm ≪≫ t₂ ≪≫ t₃ ≪≫ Functor.isoWhiskerLeft _ a, fun x => ?_⟩
  let y := (Pseudofunctor.CoGrothendieck.map π₀).obj x
  let bX := Pseudofunctor.CoGrothendieck.forget X
  let b₂ := sliceTotalBase (X := X) (π₀ ≫ jM)
  have h₁ : bX.map (t₁.inv.app x) = ((sliceTotalBase jU).app x).hom ≫ (b₁.app x).inv :=
    over_symm (q := bX) (t₁.app x) (b₁.app x) ((sliceTotalBase jU).app x) (ht₁ x)
  have h₃ : bX.map (t₃.hom.app x ≫ a.hom.app y) =
      (b₂.app x).hom ≫ ((sliceTotalDownBase j).app y).inv :=
    over_trans (q := bX) (b₂.app x) ((sliceTotalBase jM).app y) ((sliceTotalDownBase j).app y)
      (ht₃ x) (ha y)
  have h₂ : bX.map (t₂.hom.app x ≫ t₃.hom.app x ≫ a.hom.app y) =
      (b₁.app x).hom ≫ ((sliceTotalDownBase j).app y).inv :=
    over_trans (q := bX) (b₁.app x) (b₂.app x) ((sliceTotalDownBase j).app y) (ht₂ x) h₃
  exact over_trans (q := bX) (x := (Pseudofunctor.CoGrothendieck.map π).obj ((sliceTotal jU).obj x))
      ((sliceTotalBase jU).app x) (b₁.app x) ((sliceTotalDownBase j).app y)
    h₁ h₂

/-- The section over all schemes restricts to the section over the slice. -/
theorem exists_slice_section_iso (σ₀ : M₀.comp catULift.{1} ⟶ U₀) (σ : X ⟶ U)
    (a : sliceTotal jM ≅ sliceTotalDown j)
    (ha : ∀ x, (Pseudofunctor.CoGrothendieck.forget X).map (a.hom.app x) =
      ((sliceTotalBase jM).app x).hom ≫ ((sliceTotalDownBase j).app x).inv)
    (hσ : jM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} σ) ≅
      σ₀ ≫ jU) :
    ∃ s : sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.map σ ≅
        Pseudofunctor.CoGrothendieck.map σ₀ ⋙ sliceTotal jU,
      ∀ x, (Pseudofunctor.CoGrothendieck.forget U).map (s.hom.app x) =
        ((sliceTotalDownBase j).app x).hom ≫
          ((sliceTotalBase jU).app ((Pseudofunctor.CoGrothendieck.map σ₀).obj x)).inv := by
  obtain ⟨u₁, hu₁⟩ := exists_sliceTotal_whisker (Y := U) jM σ
  obtain ⟨u₂, hu₂⟩ := exists_sliceTotal_iso (X := U) hσ
  obtain ⟨u₃, hu₃⟩ := exists_sliceTotal_comp (X := U) σ₀ jU
  let b₁ := sliceTotalBase (X := U)
    (jM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} σ))
  refine ⟨Functor.isoWhiskerRight a.symm _ ≪≫ u₁.symm ≪≫ u₂ ≪≫ u₃, fun x => ?_⟩
  let y := (Pseudofunctor.CoGrothendieck.map σ₀).obj x
  let bU := Pseudofunctor.CoGrothendieck.forget U
  let b₂ := sliceTotalBase (X := U) (σ₀ ≫ jU)
  have h₀ : (Pseudofunctor.CoGrothendieck.forget X).map (a.inv.app x) =
      ((sliceTotalDownBase j).app x).hom ≫ ((sliceTotalBase jM).app x).inv :=
    over_symm (q := Pseudofunctor.CoGrothendieck.forget X) (a.app x) ((sliceTotalBase jM).app x)
      ((sliceTotalDownBase j).app x) (ha x)
  have h₁ : bU.map (u₁.inv.app x) = ((sliceTotalBase jM).app x).hom ≫ (b₁.app x).inv :=
    over_symm (q := bU) (u₁.app x) (b₁.app x) ((sliceTotalBase jM).app x) (hu₁ x)
  have h₃ : bU.map (u₂.hom.app x ≫ u₃.hom.app x) =
      (b₁.app x).hom ≫ ((sliceTotalBase jU).app y).inv :=
    over_trans (q := bU) (b₁.app x) (b₂.app x) ((sliceTotalBase jU).app y) (hu₂ x) (hu₃ x)
  have h₂ : bU.map (u₁.inv.app x ≫ u₂.hom.app x ≫ u₃.hom.app x) =
      ((sliceTotalBase jM).app x).hom ≫ ((sliceTotalBase jU).app y).inv :=
    over_trans (q := bU) (x := (Pseudofunctor.CoGrothendieck.map σ).obj ((sliceTotal jM).obj x))
      ((sliceTotalBase jM).app x) (b₁.app x) ((sliceTotalBase jU).app y) h₁ h₃
  exact over_trans (q := bU) (x := (Pseudofunctor.CoGrothendieck.map σ).obj ((sliceTotalDown j).obj x))
      (y := (Pseudofunctor.CoGrothendieck.map σ).obj ((sliceTotal jM).obj x))
      ((sliceTotalDownBase j).app x) ((sliceTotalBase jM).app x)
    ((sliceTotalBase jU).app y) h₀ h₂

/-- The families over all schemes restrict to the families over the slice. -/
theorem exists_slice_family_iso {n : ℕ} (g : X ⟶ markedCurveStack.{0} n)
    (d : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n))
    (hg : liftStrongTrans.{1} (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g) ≫
      markedCurveStackLiftToFamilies n S ≅ d) :
    ∃ (w₁ : sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.map g ≅
        sliceTotalDown (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g))
      (w₃ : Pseudofunctor.CoGrothendieck.map (liftStrongTrans.{1}
          (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g) ≫
            markedCurveStackLiftToFamilies n S) ≅ Pseudofunctor.CoGrothendieck.map d),
      ∀ x, (Pseudofunctor.CoGrothendieck.forget (markedCurveStack n)).map (w₁.hom.app x) ≫
        (sliceTotalDownBase (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g)).hom.app x ≫
          (sliceFamiliesBase S n).map (w₃.hom.app x) = (sliceTotalDownBase j).hom.app x := by
  let jg := j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g
  obtain ⟨w₁, hw₁⟩ := exists_sliceTotalDown_whisker j g
  let w₃ := coGrothendieckMapIso hg
  refine ⟨w₁.symm, w₃, fun x => ?_⟩
  have h1 : (Pseudofunctor.CoGrothendieck.forget (markedCurveStack n)).map (w₁.inv.app x) =
      ((sliceTotalDownBase j).app x).hom ≫ ((sliceTotalDownBase jg).app x).inv :=
    over_symm (q := Pseudofunctor.CoGrothendieck.forget (markedCurveStack n)) (w₁.app x)
      ((sliceTotalDownBase jg).app x) ((sliceTotalDownBase j).app x) (hw₁ x)
  have h3 : (sliceFamiliesBase S n).map (w₃.hom.app x) = 𝟙 _ :=
    (congrArg (fun m => (sliceFamiliesBase S n).map m)
      (coGrothendieckMapIso_hom_app hg x)).trans rfl
  refine (congrArg₂ (fun r r' => r ≫ (sliceTotalDownBase jg).hom.app x ≫ r') h1 h3).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (((sliceTotalDownBase j).app x).hom ≫ ·)
    ((Iso.inv_hom_id_assoc ((sliceTotalDownBase jg).app x) _))).trans ?_)
  exact Category.comp_id _

/-- The total spaces of the families over all schemes restrict to those over the slice. -/
theorem exists_slice_total_iso {n : ℕ} (g : X ⟶ markedCurveStack.{0} n)
    (d : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n))
    (hg : liftStrongTrans.{1} (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g) ≫
      markedCurveStackLiftToFamilies n S ≅ d) :
    ∃ ψ : sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.map g ⋙ familyTotal n ≅
        Pseudofunctor.CoGrothendieck.map d ⋙ sliceFamiliesTotal S n,
      (∀ x, (familyTotalBase n).app ((Pseudofunctor.CoGrothendieck.map g).obj
            ((sliceTotalDown j).obj x)) ≫ yoneda.map ((sliceTotalDownBase j).hom.app x) =
        ψ.hom.app x ≫ (sliceFamiliesTotalBase S n).app
          ((Pseudofunctor.CoGrothendieck.map d).obj x)) ∧
      ∀ i x, (familyTotalMarking n i).app ((Pseudofunctor.CoGrothendieck.map g).obj
            ((sliceTotalDown j).obj x)) ≫ ψ.hom.app x =
        yoneda.map ((sliceTotalDownBase j).hom.app x) ≫
          (Functor.whiskerLeft (coGrothendieckPrecomp (Over.forget S) (markedCurveFamilies.{0} n))
            (familiesTotalMarking n i)).app ((Pseudofunctor.CoGrothendieck.map d).obj x) := by
  let jg := j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g
  let R := Pseudofunctor.CoGrothendieck.map
    (liftStrongTrans.{1} jg ≫ markedCurveStackLiftToFamilies n S)
  obtain ⟨w₁, w₃, hw⟩ := exists_slice_family_iso g d hg
  obtain ⟨w₂, hw₂b, hw₂m⟩ : ∃ w₂ : sliceTotalDown jg ⋙ familyTotal n ≅ R ⋙ sliceFamiliesTotal S n,
      (∀ x, (familyTotalBase n).app ((sliceTotalDown jg).obj x) ≫
          yoneda.map ((sliceTotalDownBase jg).hom.app x) =
        w₂.hom.app x ≫ (sliceFamiliesTotalBase S n).app (R.obj x)) ∧
      ∀ i x, (familyTotalMarking n i).app ((sliceTotalDown jg).obj x) ≫ w₂.hom.app x =
        yoneda.map ((sliceTotalDownBase jg).hom.app x) ≫
          (Functor.whiskerLeft (coGrothendieckPrecomp (Over.forget S) (markedCurveFamilies.{0} n))
            (familiesTotalMarking n i)).app (R.obj x) := exists_familiesTotal_iso jg
  refine ⟨Functor.isoWhiskerRight w₁ (familyTotal n) ≪≫ w₂ ≪≫
    Functor.isoWhiskerRight w₃ (sliceFamiliesTotal S n), fun x => ?_, fun i x => ?_⟩
  · exact total_base (Y := yoneda) (q := Pseudofunctor.CoGrothendieck.forget _)
      (q' := sliceFamiliesBase S n)
      (K := sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.map g) (K' := sliceTotalDown jg)
      (R := R) (R' := Pseudofunctor.CoGrothendieck.map d) (familyTotalBase n)
      (sliceFamiliesTotalBase S n) w₁.hom w₂.hom w₃.hom
      (b := (sliceTotalDownBase j).hom.app x) (b' := (sliceTotalDownBase jg).hom.app x)
      (hw₂b x) (hw x)
  · exact total_mark (Y := yoneda) (q := Pseudofunctor.CoGrothendieck.forget _)
      (q' := sliceFamiliesBase S n)
      (K := sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.map g) (K' := sliceTotalDown jg)
      (R := R) (R' := Pseudofunctor.CoGrothendieck.map d) (familyTotalMarking n i)
      (Functor.whiskerLeft (coGrothendieckPrecomp (Over.forget S) (markedCurveFamilies.{0} n))
        (familiesTotalMarking n i)) w₁.hom w₂.hom w₃.hom
      (b := (sliceTotalDownBase j).hom.app x) (b' := (sliceTotalDownBase jg).hom.app x)
      (hw₂m i x) (hw x)

/-- A comparison which restricts to a vertical one over the slice is vertical. -/
theorem slice_comparison_vertical [(sliceTotalDown j).IsEquivalence]
    {π₀ : U₀ ⟶ M₀.comp catULift.{1}} {σ₀ : M₀.comp catULift.{1} ⟶ U₀} {π : U ⟶ X} {σ : X ⟶ U}
    (θ : sliceTotal jU ⋙ Pseudofunctor.CoGrothendieck.map π ≅
        Pseudofunctor.CoGrothendieck.map π₀ ⋙ sliceTotalDown j)
    (hθ : ∀ x, (Pseudofunctor.CoGrothendieck.forget X).map (θ.hom.app x) =
        ((sliceTotalBase jU).app x).hom ≫
          ((sliceTotalDownBase j).app ((Pseudofunctor.CoGrothendieck.map π₀).obj x)).inv)
    (s : sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.map σ ≅
        Pseudofunctor.CoGrothendieck.map σ₀ ⋙ sliceTotal jU)
    (hs : ∀ x, (Pseudofunctor.CoGrothendieck.forget U).map (s.hom.app x) =
        ((sliceTotalDownBase j).app x).hom ≫
          ((sliceTotalBase jU).app ((Pseudofunctor.CoGrothendieck.map σ₀).obj x)).inv)
    (κ₀ : Pseudofunctor.CoGrothendieck.map σ₀ ⋙ Pseudofunctor.CoGrothendieck.map π₀ ⟶ 𝟭 _)
    (hκ₀ : ∀ z, (κ₀.app z).base = 𝟙 z.base)
    (κ : Pseudofunctor.CoGrothendieck.map σ ⋙ Pseudofunctor.CoGrothendieck.map π ⟶ 𝟭 _)
    (hκ : ∀ z, κ.app ((sliceTotalDown j).obj z) =
      (Pseudofunctor.CoGrothendieck.map π).map (s.hom.app z) ≫
        θ.hom.app ((Pseudofunctor.CoGrothendieck.map σ₀).obj z) ≫
          (sliceTotalDown j).map (κ₀.app z)) (z : X.CoGrothendieck) :
    (Pseudofunctor.CoGrothendieck.forget X).map (κ.app z) = 𝟙 z.base := by
  let bA := sliceTotalDownBase j
  let bM := Pseudofunctor.CoGrothendieck.forget X
  refine vertical_of_essSurj (q := bM) (A := sliceTotalDown j) κ (Iso.refl bM) (fun d => ?_) z
  let y := (Pseudofunctor.CoGrothendieck.map σ₀).obj d
  let y' := (Pseudofunctor.CoGrothendieck.map π₀).obj y
  let bB := sliceTotalBase jU
  have h0 : bM.map ((sliceTotalDown j).map (κ₀.app d)) = (bA.app y').hom ≫ (bA.app d).inv := by
    have hn := bA.hom.naturality (κ₀.app d)
    have h1 : (Over.forget S).map (κ₀.app d).base = 𝟙 _ :=
      (congrArg (fun m => (Over.forget S).map m) (hκ₀ d)).trans rfl
    refine (Iso.eq_comp_inv (bA.app d)).2 (hn.trans ?_)
    exact (congrArg (_ ≫ ·) h1).trans (Category.comp_id _)
  have h2 : bM.map (θ.hom.app y ≫ (sliceTotalDown j).map (κ₀.app d)) =
      (bB.app y).hom ≫ (bA.app d).inv :=
    over_trans (q := bM) (x := (Pseudofunctor.CoGrothendieck.map π).obj ((sliceTotal jU).obj y))
      (bB.app y) (bA.app y') (bA.app d) (hθ y) h0
  have h : bM.map ((Pseudofunctor.CoGrothendieck.map π).map (s.hom.app d) ≫
      θ.hom.app y ≫ (sliceTotalDown j).map (κ₀.app d)) = (bA.app d).hom ≫ (bA.app d).inv :=
    over_trans (q := bM) (x := (Pseudofunctor.CoGrothendieck.map π).obj ((Pseudofunctor.CoGrothendieck.map σ).obj
        ((sliceTotalDown j).obj d)))
      (y := (Pseudofunctor.CoGrothendieck.map π).obj ((sliceTotal jU).obj y))
      (bA.app d) (bB.app y) (bA.app d) (hs d) h2
  exact (congrArg (fun m => bM.map m) (hκ d)).trans (h.trans (Iso.hom_inv_id (bA.app d)))
end Slice

/-- A presentation over a slice of the curves with a point, with its markings, gives chart points
for the stacks on all schemes which extend it. -/
theorem pointSectionCharts_of_slice {S : Scheme.{0}} {n : ℕ} (i : Fin n)
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (π₀ : U₀ ⟶ M₀.comp catULift.{1}) (σ₀ : M₀.comp catULift.{1} ⟶ U₀)
    (d : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n))
    (F₀ : SectionFamily (Pseudofunctor.CoGrothendieck.map π₀)
      (Pseudofunctor.CoGrothendieck.map d ⋙ sliceFamiliesBase S n)
      (Pseudofunctor.CoGrothendieck.map d ⋙ sliceFamiliesTotal S n)
      (Functor.whiskerLeft (Pseudofunctor.CoGrothendieck.map d) (sliceFamiliesTotalBase S n)))
    (κ₀ : Pseudofunctor.CoGrothendieck.map σ₀ ⋙ Pseudofunctor.CoGrothendieck.map π₀ ⟶ 𝟭 _)
    (hκ₀b : ∀ z, (κ₀.app z).base = 𝟙 z.base)
    (hκ₀ : ∀ z, F₀.sec ((Pseudofunctor.CoGrothendieck.map σ₀).obj z) ≫
        (Pseudofunctor.CoGrothendieck.map d ⋙ sliceFamiliesTotal S n).map (κ₀.app z) =
      yoneda.map ((Pseudofunctor.CoGrothendieck.map d ⋙ sliceFamiliesBase S n).map (κ₀.app z)) ≫
        (familiesTotalMarking n i).app ((coGrothendieckPrecomp (Over.forget S)
          (markedCurveFamilies.{0} n)).obj ((Pseudofunctor.CoGrothendieck.map d).obj z)))
    {X U : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U X) (σ : StackInGroupoids.Hom X U)
    (g : X.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (j : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X.toSchPseudofunctor)
    [(sliceTotalDown j).IsEquivalence]
    (jM : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (X.toSchPseudofunctor.comp catULift.{1}))
    (a : sliceTotal jM ≅ sliceTotalDown j)
    (ha : ∀ x, (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map (a.hom.app x) =
      ((sliceTotalBase jM).app x).hom ≫ ((sliceTotalDownBase j).app x).inv)
    (jU : U₀ ⟶
      (Over.forget S).op.toPseudofunctor.comp (U.toSchPseudofunctor.comp catULift.{1}))
    [(sliceTotal jU).IsEquivalence]
    (hπ : Nonempty (jU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
      (liftStrongTrans.{1} π) ≅ π₀ ≫ jM))
    (hσ : Nonempty (jM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
      (liftStrongTrans.{1} σ) ≅ σ₀ ≫ jU))
    (hg : Nonempty (liftStrongTrans.{1}
      (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g) ≫
        markedCurveStackLiftToFamilies n S ≅ d)) :
    Nonempty (pointSectionCharts π σ i g) := by
  let q := Pseudofunctor.CoGrothendieck.map d
  let G := Pseudofunctor.CoGrothendieck.map g
  obtain ⟨θ, hθ⟩ := exists_slice_projection_iso π₀ π a ha hπ.some
  obtain ⟨s, hs⟩ := exists_slice_section_iso σ₀ σ a ha hσ.some
  obtain ⟨ψ, hψb, hψm⟩ := exists_slice_total_iso g d hg.some
  obtain ⟨F, hF⟩ := F₀.exists_transfer (P := Pseudofunctor.CoGrothendieck.map π)
    (b := Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (Φ := G ⋙ familyTotal n) (p := Functor.whiskerLeft G (familyTotalBase n))
    (sliceTotalDown j) (sliceTotal jU) θ (sliceTotalDownBase j) ψ hψb
  obtain ⟨κ, hκ, hκA⟩ := F₀.exists_transfer_mark F (sliceTotalDown j) (sliceTotal jU) θ
    (sliceTotalDownBase j) ψ hF (Pseudofunctor.CoGrothendieck.map σ₀) κ₀
    (Functor.whiskerLeft q (Functor.whiskerLeft (coGrothendieckPrecomp
      (Over.forget S) (markedCurveFamilies.{0} n)) (familiesTotalMarking n i))) hκ₀
    (Pseudofunctor.CoGrothendieck.map σ) s (Functor.whiskerLeft G (familyTotalMarking n i))
    (hψm i)
  refine nonempty_pointSectionCharts π σ i g F κ fun z => (hκ z).trans ?_
  have h : yoneda.map ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map
      (κ.app z)) = 𝟙 _ :=
    (congrArg yoneda.map (slice_comparison_vertical θ hθ s hs κ₀ hκ₀b κ hκA z)).trans
      (yoneda.map_id _)
  exact (congrArg (· ≫ _) h).trans (Category.id_comp _)

end HodgeAtoms.Stack
