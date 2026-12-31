module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_maps
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.FiberedCategory.Cartesian

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

section
variable {Q U V : StackInGroupoids.{0}} {K : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{0}}
  {b : ∀ z, K.obj z ⟶ z.base}
  {h : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base}
  {p : StackInGroupoids.Hom U Q} {q : StackInGroupoids.Hom V Q}

theorem SectionStack.changeOfCoordinates
    {D : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{0}} {c : ∀ z, D.obj z ⟶ z.base}
    {h' : ∀ {z w} (f : z ⟶ w), IsPullback (D.map f) (c z) (c w) f.base}
    (A : SectionStack D c h' p) (B : SectionStack K b h p) :
    ∃ e : D ≅ K, (∀ z, e.hom.app z ≫ b z = c z) ∧
      ∀ w, (A.point w).1 ≫ e.hom.app ((CoGrothendieck.map p).obj w) = (B.point w).1 := by
  classical
  have step : ∀ {D' : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{0}}
      {c' : ∀ z, D'.obj z ⟶ z.base}
      {h'' : ∀ {z w} (f : z ⟶ w), IsPullback (D'.map f) (c' z) (c' w) f.base}
      {K' : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{0}}
      {b' : ∀ z, K'.obj z ⟶ z.base}
      {h''' : ∀ {z w} (f : z ⟶ w), IsPullback (K'.map f) (b' z) (b' w) f.base}
      (A' : SectionStack D' c' h'' p) (B' : SectionStack K' b' h''' p),
      ∃ (u : ∀ z, U.toSchPseudofunctor.obj ⟨op (D'.obj z)⟩)
        (f : ∀ z, (CoGrothendieck.map p).obj (CoGrothendieck.mk (D'.obj z) (u z)) ⟶ z),
        (∀ z, (A'.point (CoGrothendieck.mk (D'.obj z) (u z))).1 ≫ D'.map (f z) = 𝟙 (D'.obj z)) ∧
        (∀ z, (f z).base = c' z) ∧
        (∀ z {x : CoGrothendieck U.toSchPseudofunctor}
          (α : x.base ⟶ D'.obj z) (r : (CoGrothendieck.map p).obj x ⟶ z),
          r.base = α ≫ c' z →
          ∃ r' : (CoGrothendieck.map p).obj x ⟶
              (CoGrothendieck.map p).obj (CoGrothendieck.mk (D'.obj z) (u z)),
            r'.base = α ∧ r' ≫ f z = r) ∧
        ∀ {x : CoGrothendieck U.toSchPseudofunctor} {z}
          (r : (CoGrothendieck.map p).obj x ⟶ z),
          (A'.point x).1 ≫ D'.map r ≫
              ((B'.point (CoGrothendieck.mk (D'.obj z) (u z))).1 ≫ K'.map (f z)) =
            (B'.point x).1 ≫ K'.map r := by
    intro D' c' h'' K' b' h''' A' B'
    have choice : ∀ z : CoGrothendieck Q.toSchPseudofunctor,
        ∃ (u : U.toSchPseudofunctor.obj ⟨op (D'.obj z)⟩)
          (f : (CoGrothendieck.map p).obj (CoGrothendieck.mk (D'.obj z) u) ⟶ z),
          ((A'.point (CoGrothendieck.mk (D'.obj z) u)).1 ≫ D'.map f = 𝟙 (D'.obj z)) ∧
          (f.base = c' z) ∧
          ∀ {x : CoGrothendieck U.toSchPseudofunctor} (α : x.base ⟶ D'.obj z)
            (r : (CoGrothendieck.map p).obj x ⟶ z), r.base = α ≫ c' z →
            ∃ r' : (CoGrothendieck.map p).obj x ⟶
                (CoGrothendieck.map p).obj (CoGrothendieck.mk (D'.obj z) u),
              r'.base = α ∧ r' ≫ f = r := by
      intro z
      set γ := CoGrothendieck.cartesianLift z.fiber (c' z) with hγdef
      have hγb : γ.base = c' z := rfl
      set σ : D'.obj z ⟶ D'.obj (CoGrothendieck.domainCartesianLift z.fiber (c' z)) :=
        (h'' γ).lift (𝟙 _) (𝟙 _) (by rw [hγb]) with hσdef
      have hσγ : σ ≫ D'.map γ = 𝟙 (D'.obj z) := (h'' γ).lift_fst _ _ _
      have hσc : σ ≫ c' (CoGrothendieck.domainCartesianLift z.fiber (c' z)) = 𝟙 _ :=
        (h'' γ).lift_snd _ _ _
      obtain ⟨u, θ, hθ⟩ := A'.exists_point (D'.obj z)
        (CoGrothendieck.domainCartesianLift z.fiber (c' z)).fiber ⟨σ, hσc⟩
      set E := (CoGrothendieck.ι Q.toSchPseudofunctor (D'.obj z)).mapIso θ with hEdef
      have e1 : σ ≫ D'.map E.hom = (A'.point (CoGrothendieck.mk (D'.obj z) u)).1 := by
        have hh := sectionPresheaf_map_comp D' c' h'' ((CoGrothendieck.ι _ _).map θ.hom)
          (A'.point (CoGrothendieck.mk (D'.obj z) u))
        rw [hθ] at hh
        exact hh.trans (Category.id_comp _)
      have e2 : (A'.point (CoGrothendieck.mk (D'.obj z) u)).1 ≫ D'.map E.inv = σ := by
        rw [← e1, Category.assoc, ← D'.map_comp, Iso.hom_inv_id, D'.map_id, Category.comp_id]
      have hfA : (A'.point (CoGrothendieck.mk (D'.obj z) u)).1 ≫ D'.map (E.inv ≫ γ) =
          𝟙 (D'.obj z) := by
        rw [D'.map_comp, ← Category.assoc, e2]
        exact hσγ
      have hfbase : (E.inv ≫ γ).base = c' z := by
        show E.inv.base ≫ γ.base = c' z
        rw [show E.inv.base = 𝟙 (D'.obj z) from rfl, hγb]
        exact Category.id_comp _
      refine ⟨u, E.inv ≫ γ, hfA, hfbase, ?_⟩
      intro x α r hr
      haveI : (CoGrothendieck.forget Q.toSchPseudofunctor).IsStronglyCartesian (c' z) γ :=
        CoGrothendieck.isStronglyCartesian_homCartesianLift z.fiber (c' z)
      haveI : (CoGrothendieck.forget Q.toSchPseudofunctor).IsHomLift r.base r :=
        Functor.IsHomLift.map r
      obtain ⟨χ, ⟨hχlift, hχfac⟩, -⟩ :=
        Functor.IsStronglyCartesian.universal_property (CoGrothendieck.forget _) (c' z) γ α r.base hr r
      haveI := hχlift
      have hχb : χ.base = α := by
        have hh := IsHomLift.fac' (CoGrothendieck.forget _) α χ
        simpa using hh
      refine ⟨χ ≫ E.hom, ?_, ?_⟩
      · show χ.base ≫ E.hom.base = α
        rw [show E.hom.base = 𝟙 (D'.obj z) from rfl, Category.comp_id]
        exact hχb
      · calc (χ ≫ E.hom) ≫ (E.inv ≫ γ) = χ ≫ γ := by
              rw [Category.assoc χ E.hom (E.inv ≫ γ), ← Category.assoc E.hom E.inv γ,
                Iso.hom_inv_id, Category.id_comp]
          _ = r := hχfac
    choose u f hfA hfb hfact using choice
    refine ⟨u, f, hfA, hfb, hfact, ?_⟩
    intro x z r
    set α := (A'.point x).1 ≫ D'.map r with hαdef
    have hf' : r.base = α ≫ c' z := by
      rw [hαdef, Category.assoc, (h'' r).w, ← Category.assoc, (A'.point x).2, Category.id_comp]
    obtain ⟨r', hr'b, hr'f⟩ := hfact z α r hf'
    have he : (sectionPresheaf D' c' h'').map r'.op
        (A'.point (CoGrothendieck.mk (D'.obj z) (u z))) = A'.point x := by
      refine sectionPresheaf_map_eq D' c' h'' r' _ _ ?_
      rw [hr'b]
      refine (h'' (f z)).hom_ext ?_ ?_
      · calc (((A'.point x).1 ≫ D'.map r') ≫ D'.map (f z))
            = α := by
              rw [hαdef, Category.assoc, ← D'.map_comp, hr'f]
          _ = (α ≫ (A'.point (CoGrothendieck.mk (D'.obj z) (u z))).1) ≫ D'.map (f z) := by
              rw [Category.assoc, hfA z, Category.comp_id]
      · calc (((A'.point x).1 ≫ D'.map r') ≫
              c' ((CoGrothendieck.map p).obj (CoGrothendieck.mk (D'.obj z) (u z))))
            = α := by
              rw [hαdef, Category.assoc, (h'' r').w, ← Category.assoc, (A'.point x).2,
                Category.id_comp, hr'b]
          _ = (α ≫ (A'.point (CoGrothendieck.mk (D'.obj z) (u z))).1) ≫
              c' ((CoGrothendieck.map p).obj (CoGrothendieck.mk (D'.obj z) (u z))) := by
              rw [Category.assoc, (A'.point (CoGrothendieck.mk (D'.obj z) (u z))).2]
              exact (Category.comp_id α).symm
    obtain ⟨g, hg, -⟩ := A'.exists_lift α r' hr'b he
    have hφb : (CoGrothendieck.Hom.mk α g :
        x ⟶ CoGrothendieck.mk (D'.obj z) (u z)).base = α := rfl
    have hpc := B'.point_comp (CoGrothendieck.Hom.mk α g :
      x ⟶ CoGrothendieck.mk (D'.obj z) (u z))
    rw [hg, hφb] at hpc
    calc (A'.point x).1 ≫ D'.map r ≫
          ((B'.point (CoGrothendieck.mk (D'.obj z) (u z))).1 ≫ K'.map (f z))
        = α ≫ ((B'.point (CoGrothendieck.mk (D'.obj z) (u z))).1 ≫ K'.map (f z)) := by
          rw [hαdef, Category.assoc]
      _ = (α ≫ (B'.point (CoGrothendieck.mk (D'.obj z) (u z))).1) ≫ K'.map (f z) :=
          (Category.assoc _ _ _).symm
      _ = ((B'.point x).1 ≫ K'.map r') ≫ K'.map (f z) := by rw [← hpc]
      _ = (B'.point x).1 ≫ K'.map (r' ≫ f z) := by rw [Category.assoc, K'.map_comp]
      _ = (B'.point x).1 ≫ K'.map r := by rw [hr'f]
  obtain ⟨u₁, f₁, hf₁A, hf₁b, -, hform₁⟩ := step A B
  obtain ⟨u₂, f₂, hf₂B, hf₂c, -, hform₂⟩ := step B A
  have hhom : ∀ z, ((B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫ K.map (f₁ z)) ≫
      ((A.point (CoGrothendieck.mk (K.obj z) (u₂ z))).1 ≫ D.map (f₂ z)) = 𝟙 (D.obj z) := by
    intro z
    calc ((B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫ K.map (f₁ z)) ≫
          ((A.point (CoGrothendieck.mk (K.obj z) (u₂ z))).1 ≫ D.map (f₂ z))
        = (B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫ K.map (f₁ z) ≫
          ((A.point (CoGrothendieck.mk (K.obj z) (u₂ z))).1 ≫ D.map (f₂ z)) :=
        Category.assoc _ _ _
      _ = (A.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫ D.map (f₁ z) := hform₂ (f₁ z)
      _ = 𝟙 (D.obj z) := hf₁A z
  have hopp : ∀ z, ((A.point (CoGrothendieck.mk (K.obj z) (u₂ z))).1 ≫ D.map (f₂ z)) ≫
      ((B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫ K.map (f₁ z)) = 𝟙 (K.obj z) := by
    intro z
    calc ((A.point (CoGrothendieck.mk (K.obj z) (u₂ z))).1 ≫ D.map (f₂ z)) ≫
          ((B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫ K.map (f₁ z))
        = (A.point (CoGrothendieck.mk (K.obj z) (u₂ z))).1 ≫ D.map (f₂ z) ≫
          ((B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫ K.map (f₁ z)) :=
        Category.assoc _ _ _
      _ = (B.point (CoGrothendieck.mk (K.obj z) (u₂ z))).1 ≫ K.map (f₂ z) := hform₁ (f₂ z)
      _ = 𝟙 (K.obj z) := hf₂B z
  have hnat : ∀ {X Y : CoGrothendieck Q.toSchPseudofunctor} (r : X ⟶ Y),
      D.map r ≫ ((B.point (CoGrothendieck.mk (D.obj Y) (u₁ Y))).1 ≫ K.map (f₁ Y)) =
        ((B.point (CoGrothendieck.mk (D.obj X) (u₁ X))).1 ≫ K.map (f₁ X)) ≫ K.map r := by
    intro X Y r
    have hh := hform₁ (f₁ X ≫ r)
    rw [D.map_comp, K.map_comp,
      Category.assoc (D.map (f₁ X)) (D.map r)
        ((B.point (CoGrothendieck.mk (D.obj Y) (u₁ Y))).1 ≫ K.map (f₁ Y)),
      ← Category.assoc ((A.point (CoGrothendieck.mk (D.obj X) (u₁ X))).1) (D.map (f₁ X))
        (D.map r ≫ ((B.point (CoGrothendieck.mk (D.obj Y) (u₁ Y))).1 ≫ K.map (f₁ Y))),
      ← Category.assoc ((B.point (CoGrothendieck.mk (D.obj X) (u₁ X))).1) (K.map (f₁ X)) (K.map r),
      hf₁A X] at hh
    exact (Category.id_comp _).trans hh
  refine ⟨NatIso.ofComponents (fun z => {
    hom := (B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫ K.map (f₁ z)
    inv := (A.point (CoGrothendieck.mk (K.obj z) (u₂ z))).1 ≫ D.map (f₂ z)
    hom_inv_id := hhom z
    inv_hom_id := hopp z }) hnat, ?_, ?_⟩
  · intro z
    show ((B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫ K.map (f₁ z)) ≫ b z = c z
    calc ((B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫ K.map (f₁ z)) ≫ b z
        = (B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫ (K.map (f₁ z) ≫ b z) :=
        Category.assoc _ _ _
      _ = (B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫
          (b ((CoGrothendieck.map p).obj (CoGrothendieck.mk (D.obj z) (u₁ z))) ≫ (f₁ z).base) := by
        rw [(h (f₁ z)).w]
      _ = ((B.point (CoGrothendieck.mk (D.obj z) (u₁ z))).1 ≫
          b ((CoGrothendieck.map p).obj (CoGrothendieck.mk (D.obj z) (u₁ z)))) ≫ (f₁ z).base :=
        (Category.assoc _ _ _).symm
      _ = (f₁ z).base := by rw [(B.point _).2, Category.id_comp]
      _ = c z := hf₁b z
  · intro w
    show (A.point w).1 ≫ ((B.point (CoGrothendieck.mk (D.obj ((CoGrothendieck.map p).obj w))
      (u₁ ((CoGrothendieck.map p).obj w)))).1 ≫ K.map (f₁ ((CoGrothendieck.map p).obj w))) =
        (B.point w).1
    have hh := hform₁ (x := w) (z := (CoGrothendieck.map p).obj w) (𝟙 _)
    rw [D.map_id, K.map_id, Category.id_comp, Category.comp_id] at hh
    exact hh
end
end HodgeAtoms.Stack
