module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Opposite
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (g : GeometricMorphism J K)

/-- Sections of a direct image are detected by evaluation. -/
theorem evaluateDirectImageSection_ext {F : Sheaf K (Type w)} {V : C}
    {x y : (g.R.obj F).obj.obj (op V)}
    (h : ∀ (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
      evaluateDirectImageSection g p x = evaluateDirectImageSection g p y) : x = y := by
  apply yonedaEquiv.symm.injective
  apply ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm.injective
  apply (g.adj.homEquiv _ _).symm.injective
  ext U p
  exact h U.unop p

/-- On a ring section the direct-image transpose evaluates to its prescribed pullback. -/
theorem evaluateDirectImageSection_ring {A : Sheaf J CommRingCat.{w}}
    {T : Sheaf K CommRingCat.{w}} (a : (ringedInverseImage g).obj A ⟶ T)
    {V : C} {U : D} (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x : A.obj.obj (op V)) :
    evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj T) g p
      (((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ a).hom.app (op V) x) =
      cotangentPulledBackRingSections g a p x :=
  ((cotangentPulledBackRingSections_exists g a p).choose_spec x).symm


/-- Evaluation of a transpose is evaluation of the original morphism on the
inverse image of the section represented by the Yoneda map. -/
theorem evaluateDirectImageSection_transpose {X : Sheaf J (Type w)} {Y : Sheaf K (Type w)}
    (f : g.L.obj X ⟶ Y) {V : C} {U : D} (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (x : X.obj.obj (op V)) :
    evaluateDirectImageSection g p (((g.adj.homEquiv X Y) f).hom.app (op V) x) =
      (g.L.map (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) X).symm
        (yonedaEquiv.symm x)) ≫ f).hom.app (op U) p := by
  have e : yonedaEquiv.symm (((g.adj.homEquiv X Y) f).hom.app (op V) x) =
      yonedaEquiv.symm x ≫ (sheafToPresheaf J _).map ((g.adj.homEquiv X Y) f) :=
    (yonedaEquiv_symm_naturality_right V _ x).symm
  unfold evaluateDirectImageSection
  rw [e, Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_left_symm,
    Equiv.symm_apply_apply]

/-- Evaluation identifies sections of the direct image with maps from the
inverse image of the sheafified representable. -/
theorem evaluateDirectImageSection_equiv (g : GeometricMorphism J K)
    (F : Sheaf K (Type w)) (V : C) :
    ∃ e : (g.R.obj F).obj.obj (op V) ≃
        (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) ⟶ F),
      ∀ x U p, (e x).hom.app (op U) p = evaluateDirectImageSection g p x := by
  let Y := (presheafToSheaf J (Type w)).obj (yoneda.obj V)
  exact ⟨(yonedaEquiv (X := V) (F := (g.R.obj F).obj)).symm.trans
    (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) (g.R.obj F)).symm.trans
      (g.adj.homEquiv Y F).symm), fun _ _ _ => rfl⟩

end HodgeAtoms.Stack
