module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard.data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.quotient_linear_compat.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.module_truncation_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.eqToIso_pushforward_app_toMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_compatibility_comp
public import StacksFrontier.Deformation.ToposThickening.IdealKernelExistence

public noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

/-- For any monoidal functor `F` between quotient fibres (with their chosen Picard monoidal
structures) equipped with a natural section map `Fsec` compatible with the tensorator on
chosen contracted sections, the oplax unit `η F : F(𝟙) ⟶ 𝟙` carries the image of a left
unit section of the source to any left unit section of the target. -/
theorem sliceQuotient_monoidal_eta_section
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'} {U : C}
    (F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    ∀ [F.Monoidal]
      (Fsec : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
        x.torsor.sheaf.obj.obj (op W) → (F.obj x).torsor.sheaf.obj.obj (op W)),
      (∀ {x y : sliceQuotientObjects J A B d U} (f : x ⟶ y) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)),
        (F.map f).toIso.hom.hom.hom.app (op W) (Fsec x W p) =
          Fsec y W (f.toIso.hom.hom.hom.app (op W) p)) →
      (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (Functor.LaxMonoidal.μ F x y).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J A' B' d' U (F.obj x) (F.obj y) W
              (Fsec x W p) (Fsec y W q)) =
          Fsec (x ⊗ y) W (quotientPicardSection J A B d U x y W p q)) →
      ∀ (W : Over U)
        (e : (𝟙_ (sliceQuotientObjects J A B d U)).torsor.sheaf.obj.obj (op W))
        (_ : ∀ (y : sliceQuotientObjects J A B d U) (q : y.torsor.sheaf.obj.obj (op W)),
          (λ_ y).hom.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J A B d U _ y W e q) = q)
        (e' : (𝟙_ (sliceQuotientObjects J A' B' d' U)).torsor.sheaf.obj.obj (op W))
        (_ : ∀ (y : sliceQuotientObjects J A' B' d' U) (q : y.torsor.sheaf.obj.obj (op W)),
          (λ_ y).hom.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J A' B' d' U _ y W e' q) = q),
        (Functor.OplaxMonoidal.η F).toIso.hom.hom.hom.app (op W) (Fsec _ W e) = e' := by
  letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
    quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
  letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
    quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
  intro hF Fsec hmap hten W e he e' he'
  let X : sliceQuotientObjects J A B d U := 𝟙_ (sliceQuotientObjects J A B d U)
  let ε : 𝟙_ (sliceQuotientObjects J A' B' d' U) ⟶ F.obj X := Functor.LaxMonoidal.ε F
  have hspec' := (quotientPicardSection_spec J A' B' d').1 U
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op W))
    (Fsec X W e) (ε.toIso.hom.hom.hom.app (op W) e')
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)).surjective g
  have hu : (λ_ (F.obj X)).hom =
      (ε ▷ F.obj X) ≫ Functor.LaxMonoidal.μ F X X ≫ F.map (λ_ X).hom :=
    Functor.LaxMonoidal.left_unitality F X
  have hw : ε ▷ F.obj X = ε ⊗ₘ 𝟙 (F.obj X) :=
    (MonoidalCategory.tensorHom_id ε (F.obj X)).symm
  have h₁ : (ε ▷ F.obj X).toIso.hom.hom.hom.app (op W)
      (quotientPicardSection J A' B' d' U _ (F.obj X) W e' (Fsec X W e)) =
      quotientPicardSection J A' B' d' U (F.obj X) (F.obj X) W
        (ε.toIso.hom.hom.hom.app (op W) e') (Fsec X W e) := by
    rw [hw]
    exact hspec'.2.2.2.2.2.2.2.2 ε (𝟙 (F.obj X)) W e' (Fsec X W e)
  have h₂ : Fsec X W e =
      (F.map (λ_ X).hom).toIso.hom.hom.hom.app (op W)
        ((Functor.LaxMonoidal.μ F X X).toIso.hom.hom.hom.app (op W)
          ((ε ▷ F.obj X).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J A' B' d' U _ (F.obj X) W e' (Fsec X W e)))) :=
    (he' (F.obj X) (Fsec X W e)).symm.trans
      (congrArg (fun k => k.toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J A' B' d' U _ (F.obj X) W e' (Fsec X W e))) hu)
  have h₃ : Fsec X W e = abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) a • Fsec X W e := by
    refine h₂.trans ?_
    rw [h₁, ← hg]
    have hbal := (hspec'.2.1 (F.obj X) (F.obj X) W a.toAdd (Fsec X W e) (Fsec X W e)).1
    have ha : Multiplicative.ofAdd a.toAdd = a := rfl
    rw [ha] at hbal
    rw [hbal, (Functor.LaxMonoidal.μ F X X).toIso.hom.map_smul,
      (F.map (λ_ X).hom).toIso.hom.map_smul, hten X X W e e, hmap (λ_ X).hom W _, he X e]
  have hε : ε.toIso.hom.hom.hom.app (op W) e' = Fsec X W e := hg.symm.trans h₃.symm
  rw [← hε]
  exact congrArg (fun k => k.toIso.hom.hom.hom.app (op W) e') (Functor.Monoidal.ε_η F)

/-- Two monoidal endofunctors `Sd`, `Se` intertwined by `scIso : Sd ⋙ G ≅ G ⋙ Se` with a monoidal
functor `G` between quotient fibres satisfy the unit-compatibility square whenever `Se` is
identified with a functor `He` carrying natural generator sections and `η G`, `η Sd`, `η Se`,
and `scIso` act compatibly on chosen unit sections. -/
theorem sliceQuotient_scalarOnUnit_of_sections
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'} {U : C}
    [MonoidalCategory (sliceQuotientObjects J A B d U)]
    [MonoidalCategory (sliceQuotientObjects J A' B' d' U)]
    (G : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U) [G.Monoidal]
    (Sd : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d U) [Sd.Monoidal]
    (Se : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A' B' d' U) [Se.Monoidal]
    (He : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A' B' d' U)
    (βe : Se ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ He)
    (scIso : Sd ⋙ G ≅ G ⋙ Se)
    (Gsec : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (G.obj x).torsor.sheaf.obj.obj (op W))
    (gen_e : ∀ (x : sliceQuotientObjects J A' B' d' U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (He.obj x).torsor.sheaf.obj.obj (op W))
    (u_d : ∀ W : Over U, (𝟙_ (sliceQuotientObjects J A B d U)).torsor.sheaf.obj.obj (op W))
    (u_e : ∀ W : Over U, (𝟙_ (sliceQuotientObjects J A' B' d' U)).torsor.sheaf.obj.obj (op W))
    (sec : ∀ W : Over U, (Sd.obj (𝟙_ (sliceQuotientObjects J A B d U))).torsor.sheaf.obj.obj (op W))
    (hGmap : ∀ {x y : sliceQuotientObjects J A B d U} (f : x ⟶ y) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (G.map f).toIso.hom.hom.hom.app (op W) (Gsec x W p) =
        Gsec y W (f.toIso.hom.hom.hom.app (op W) p))
    (hgen_e : ∀ {x y : sliceQuotientObjects J A' B' d' U} (f : x ⟶ y) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (He.map f).toIso.hom.hom.hom.app (op W) (gen_e x W p) =
        gen_e y W (f.toIso.hom.hom.hom.app (op W) p))
    (hηg : ∀ W : Over U,
      (Functor.OplaxMonoidal.η G).toIso.hom.hom.hom.app (op W)
        (Gsec (𝟙_ (sliceQuotientObjects J A B d U)) W (u_d W)) = u_e W)
    (hηd : ∀ W : Over U,
      (Functor.OplaxMonoidal.η Sd).toIso.hom.hom.hom.app (op W) (sec W) = u_d W)
    (hηe : ∀ W : Over U,
      (Functor.OplaxMonoidal.η Se).toIso.hom.hom.hom.app (op W)
        ((βe.inv.app (𝟙_ (sliceQuotientObjects J A' B' d' U))).toIso.hom.hom.hom.app (op W)
          (gen_e (𝟙_ (sliceQuotientObjects J A' B' d' U)) W (u_e W))) = u_e W)
    (hsc : ∀ W : Over U,
      (scIso.hom.app (𝟙_ (sliceQuotientObjects J A B d U))).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd.obj (𝟙_ (sliceQuotientObjects J A B d U))) W (sec W)) =
        (βe.inv.app (G.obj (𝟙_ (sliceQuotientObjects J A B d U)))).toIso.hom.hom.hom.app (op W)
          (gen_e (G.obj (𝟙_ (sliceQuotientObjects J A B d U))) W
            (Gsec (𝟙_ (sliceQuotientObjects J A B d U)) W (u_d W)))) :
    scIso.hom.app (𝟙_ (sliceQuotientObjects J A B d U)) ≫
        Se.map (Functor.OplaxMonoidal.η G) ≫ Functor.OplaxMonoidal.η Se =
      G.map (Functor.OplaxMonoidal.η Sd) ≫ Functor.OplaxMonoidal.η G := by
  refine sliceQuotient_hom_ext_of_local J A' B' d' U
    (fun _ => PUnit.{1})
    (fun X => ⟨⊤, (J.over U).top_mem X, fun _ _ _ => ⟨PUnit.unit⟩⟩)
    (fun W _ => Gsec (Sd.obj (𝟙_ (sliceQuotientObjects J A B d U))) W (sec W))
    (fun W _ => ?_)
  change (Functor.OplaxMonoidal.η Se).toIso.hom.hom.hom.app (op W)
      ((Se.map (Functor.OplaxMonoidal.η G)).toIso.hom.hom.hom.app (op W)
        ((scIso.hom.app (𝟙_ (sliceQuotientObjects J A B d U))).toIso.hom.hom.hom.app (op W)
          (Gsec (Sd.obj (𝟙_ (sliceQuotientObjects J A B d U))) W (sec W)))) =
    (Functor.OplaxMonoidal.η G).toIso.hom.hom.hom.app (op W)
      ((G.map (Functor.OplaxMonoidal.η Sd)).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd.obj (𝟙_ (sliceQuotientObjects J A B d U))) W (sec W)))
  have hnat : (Se.map (Functor.OplaxMonoidal.η G)).toIso.hom.hom.hom.app (op W)
      ((βe.inv.app (G.obj (𝟙_ (sliceQuotientObjects J A B d U)))).toIso.hom.hom.hom.app (op W)
        (gen_e (G.obj (𝟙_ (sliceQuotientObjects J A B d U))) W
          (Gsec (𝟙_ (sliceQuotientObjects J A B d U)) W (u_d W)))) =
      (βe.inv.app (𝟙_ (sliceQuotientObjects J A' B' d' U))).toIso.hom.hom.hom.app (op W)
        ((He.map (Functor.OplaxMonoidal.η G)).toIso.hom.hom.hom.app (op W)
          (gen_e (G.obj (𝟙_ (sliceQuotientObjects J A B d U))) W
            (Gsec (𝟙_ (sliceQuotientObjects J A B d U)) W (u_d W)))) := by
    have hn := congrArg (fun k => k.toIso.hom.hom.hom.app (op W)
        (gen_e (G.obj (𝟙_ (sliceQuotientObjects J A B d U))) W
          (Gsec (𝟙_ (sliceQuotientObjects J A B d U)) W (u_d W))))
      (βe.inv.naturality (Functor.OplaxMonoidal.η G))
    exact hn.symm
  have hL : (Functor.OplaxMonoidal.η Se).toIso.hom.hom.hom.app (op W)
      ((Se.map (Functor.OplaxMonoidal.η G)).toIso.hom.hom.hom.app (op W)
        ((scIso.hom.app (𝟙_ (sliceQuotientObjects J A B d U))).toIso.hom.hom.hom.app (op W)
          (Gsec (Sd.obj (𝟙_ (sliceQuotientObjects J A B d U))) W (sec W)))) = u_e W := by
    rw [hsc W, hnat, hgen_e _ W _, hηg W, hηe W]
  have hR : (Functor.OplaxMonoidal.η G).toIso.hom.hom.hom.app (op W)
      ((G.map (Functor.OplaxMonoidal.η Sd)).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd.obj (𝟙_ (sliceQuotientObjects J A B d U))) W (sec W))) = u_e W := by
    rw [hGmap _ W _, hηd W, hηg W]
  exact hL.trans hR.symm

/-- Local section verification of the unit scalar-compatibility cell between two abelian quotient
stack fibres. -/
theorem sliceQuotient_scalarCompat_one
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {e : A' ⟶ B'} {U : C}
    (G : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' e U)
    (Gsec : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (G.obj x).torsor.sheaf.obj.obj (op W))
    (hGmap : ∀ {x y : sliceQuotientObjects J A B d U} (u : x ⟶ y) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      (G.map u).toIso.hom.hom.hom.app (op W) (Gsec x W p) =
        Gsec y W (u.toIso.hom.hom.hom.app (op W) p))
    (Sd1 : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d U)
    (Se1 : sliceQuotientObjects J A' B' e U ⥤ sliceQuotientObjects J A' B' e U)
    (Hd1 : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d U)
    (He1 : sliceQuotientObjects J A' B' e U ⥤ sliceQuotientObjects J A' B' e U)
    (χd1 : Sd1 ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ Hd1) (χe1 : Se1 ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ He1)
    (sc1 : Sd1 ⋙ G ≅ G ⋙ Se1)
    (scalOne_d : Sd1 ≅ 𝟭 _) (scalOne_e : Se1 ≅ 𝟭 _)
    (gen_d1 : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (Hd1.obj x).torsor.sheaf.obj.obj (op W))
    (gen_e1 : ∀ (x : sliceQuotientObjects J A' B' e U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (He1.obj x).torsor.sheaf.obj.obj (op W))
    (x : sliceQuotientObjects J A B d U)
    (hsc1 : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (sc1.hom.app x).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd1.obj x) W ((χd1.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d1 x W p))) =
        (χe1.inv.app (G.obj x)).toIso.hom.hom.hom.app (op W) (gen_e1 (G.obj x) W (Gsec x W p)))
    (h1d : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (scalOne_d.hom.app x).toIso.hom.hom.hom.app (op W)
        ((χd1.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d1 x W p)) = p)
    (h1e : ∀ (W : Over U) (p : (G.obj x).torsor.sheaf.obj.obj (op W)),
      (scalOne_e.hom.app (G.obj x)).toIso.hom.hom.hom.app (op W)
        ((χe1.inv.app (G.obj x)).toIso.hom.hom.hom.app (op W) (gen_e1 (G.obj x) W p)) = p) :
    sc1.hom.app x ≫ scalOne_e.hom.app (G.obj x) = G.map (scalOne_d.hom.app x) := by
  refine sliceQuotient_hom_ext_of_local J A' B' e U
    (fun W => x.torsor.sheaf.obj.obj (op W))
    (sliceQuotient_sections_local J A B d U x)
    (fun W p => Gsec (Sd1.obj x) W ((χd1.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d1 x W p)))
    (fun W p => ?_)
  change (scalOne_e.hom.app (G.obj x)).toIso.hom.hom.hom.app (op W)
      ((sc1.hom.app x).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd1.obj x) W ((χd1.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d1 x W p)))) =
    (G.map (scalOne_d.hom.app x)).toIso.hom.hom.hom.app (op W)
      (Gsec (Sd1.obj x) W ((χd1.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d1 x W p)))
  have hsm := hGmap (scalOne_d.hom.app x) W
    ((χd1.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d1 x W p))
  dsimp only [Functor.id_obj] at hsm
  rw [hsc1 W p, h1e W (Gsec x W p), hsm, h1d W p]

/-- Local section verification of the zero scalar-compatibility cell between two abelian quotient
stack fibres. -/
theorem sliceQuotient_scalarCompat_zero
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {e : A' ⟶ B'} {U : C}
    [MonoidalCategory (sliceQuotientObjects J A B d U)]
    [MonoidalCategory (sliceQuotientObjects J A' B' e U)]
    (G : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' e U) [G.Monoidal]
    (Gsec : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (G.obj x).torsor.sheaf.obj.obj (op W))
    (hGmap : ∀ {x y : sliceQuotientObjects J A B d U} (u : x ⟶ y) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      (G.map u).toIso.hom.hom.hom.app (op W) (Gsec x W p) =
        Gsec y W (u.toIso.hom.hom.hom.app (op W) p))
    (Sd0 : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d U)
    (Se0 : sliceQuotientObjects J A' B' e U ⥤ sliceQuotientObjects J A' B' e U)
    (Hd0 : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d U)
    (He0 : sliceQuotientObjects J A' B' e U ⥤ sliceQuotientObjects J A' B' e U)
    (χd0 : Sd0 ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ Hd0) (χe0 : Se0 ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ He0)
    (sc0 : Sd0 ⋙ G ≅ G ⋙ Se0)
    (scalZero_d : Sd0 ≅ 𝟙_ _) (scalZero_e : Se0 ≅ 𝟙_ _)
    (gen_d0 : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (Hd0.obj x).torsor.sheaf.obj.obj (op W))
    (gen_e0 : ∀ (x : sliceQuotientObjects J A' B' e U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (He0.obj x).torsor.sheaf.obj.obj (op W))
    (u_d : ∀ W : Over U, (𝟙_ (sliceQuotientObjects J A B d U)).torsor.sheaf.obj.obj (op W))
    (u_e : ∀ W : Over U, (𝟙_ (sliceQuotientObjects J A' B' e U)).torsor.sheaf.obj.obj (op W))
    (x : sliceQuotientObjects J A B d U)
    (hsc0 : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (sc0.hom.app x).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd0.obj x) W ((χd0.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d0 x W p))) =
        (χe0.inv.app (G.obj x)).toIso.hom.hom.hom.app (op W) (gen_e0 (G.obj x) W (Gsec x W p)))
    (h0d : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (scalZero_d.hom.app x).toIso.hom.hom.hom.app (op W)
        ((χd0.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d0 x W p)) = u_d W)
    (h0e : ∀ (W : Over U) (p : (G.obj x).torsor.sheaf.obj.obj (op W)),
      (scalZero_e.hom.app (G.obj x)).toIso.hom.hom.hom.app (op W)
        ((χe0.inv.app (G.obj x)).toIso.hom.hom.hom.app (op W) (gen_e0 (G.obj x) W p)) = u_e W)
    (hηg : ∀ W : Over U,
      (Functor.OplaxMonoidal.η G).toIso.hom.hom.hom.app (op W)
        (Gsec (𝟙_ (sliceQuotientObjects J A B d U)) W (u_d W)) = u_e W) :
    sc0.hom.app x ≫ scalZero_e.hom.app (G.obj x) =
      G.map (scalZero_d.hom.app x) ≫ Functor.OplaxMonoidal.η G := by
  refine sliceQuotient_hom_ext_of_local J A' B' e U
    (fun W => x.torsor.sheaf.obj.obj (op W))
    (sliceQuotient_sections_local J A B d U x)
    (fun W p => Gsec (Sd0.obj x) W ((χd0.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d0 x W p)))
    (fun W p => ?_)
  change (scalZero_e.hom.app (G.obj x)).toIso.hom.hom.hom.app (op W)
      ((sc0.hom.app x).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd0.obj x) W ((χd0.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d0 x W p)))) =
    (Functor.OplaxMonoidal.η G).toIso.hom.hom.hom.app (op W)
      ((G.map (scalZero_d.hom.app x)).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd0.obj x) W ((χd0.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d0 x W p))))
  have hsm : (G.map (scalZero_d.hom.app x)).toIso.hom.hom.hom.app (op W)
      (Gsec (Sd0.obj x) W ((χd0.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d0 x W p))) =
      Gsec (𝟙_ (sliceQuotientObjects J A B d U)) W
        ((scalZero_d.hom.app x).toIso.hom.hom.hom.app (op W)
          ((χd0.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d0 x W p))) :=
    hGmap (scalZero_d.hom.app x) W _
  rw [hsc0 W p, h0e W (Gsec x W p), hsm, h0d W p, hηg W]

/-- Local section verification of the multiplication scalar-compatibility cell between two abelian
quotient stack fibres. -/
theorem sliceQuotient_scalarCompat_mul
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {e : A' ⟶ B'} {U : C}
    (G : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' e U)
    (Gsec : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (G.obj x).torsor.sheaf.obj.obj (op W))
    (hGmap : ∀ {x y : sliceQuotientObjects J A B d U} (u : x ⟶ y) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      (G.map u).toIso.hom.hom.hom.app (op W) (Gsec x W p) =
        Gsec y W (u.toIso.hom.hom.hom.app (op W) p))
    (Sd_st Sd_s Sd_t : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d U)
    (Se_st Se_s Se_t : sliceQuotientObjects J A' B' e U ⥤ sliceQuotientObjects J A' B' e U)
    (Hd_st Hd_s Hd_t : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d U)
    (He_st He_s He_t : sliceQuotientObjects J A' B' e U ⥤ sliceQuotientObjects J A' B' e U)
    (χd_st : Sd_st ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ Hd_st)
    (χd_s : Sd_s ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ Hd_s)
    (χd_t : Sd_t ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ Hd_t)
    (χe_st : Se_st ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ He_st)
    (χe_s : Se_s ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ He_s)
    (χe_t : Se_t ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ He_t)
    (sc_st : Sd_st ⋙ G ≅ G ⋙ Se_st)
    (sc_s : Sd_s ⋙ G ≅ G ⋙ Se_s)
    (sc_t : Sd_t ⋙ G ≅ G ⋙ Se_t)
    (scalMul_d : Sd_st ≅ Sd_t ⋙ Sd_s) (scalMul_e : Se_st ≅ Se_t ⋙ Se_s)
    (gen_d_st : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (Hd_st.obj x).torsor.sheaf.obj.obj (op W))
    (gen_d_s : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (Hd_s.obj x).torsor.sheaf.obj.obj (op W))
    (gen_d_t : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (Hd_t.obj x).torsor.sheaf.obj.obj (op W))
    (gen_e_st : ∀ (x : sliceQuotientObjects J A' B' e U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (He_st.obj x).torsor.sheaf.obj.obj (op W))
    (gen_e_s : ∀ (x : sliceQuotientObjects J A' B' e U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (He_s.obj x).torsor.sheaf.obj.obj (op W))
    (gen_e_t : ∀ (x : sliceQuotientObjects J A' B' e U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (He_t.obj x).torsor.sheaf.obj.obj (op W))
    (hgen_e_s_map : ∀ {x y : sliceQuotientObjects J A' B' e U} (u : x ⟶ y) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      (He_s.map u).toIso.hom.hom.hom.app (op W) (gen_e_s x W p) =
        gen_e_s y W (u.toIso.hom.hom.hom.app (op W) p))
    (x : sliceQuotientObjects J A B d U)
    (hsc_st : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (sc_st.hom.app x).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd_st.obj x) W ((χd_st.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_st x W p))) =
        (χe_st.inv.app (G.obj x)).toIso.hom.hom.hom.app (op W) (gen_e_st (G.obj x) W (Gsec x W p)))
    (hsc_s : ∀ (W : Over U) (p : (Sd_t.obj x).torsor.sheaf.obj.obj (op W)),
      (sc_s.hom.app (Sd_t.obj x)).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd_s.obj (Sd_t.obj x)) W
          ((χd_s.inv.app (Sd_t.obj x)).toIso.hom.hom.hom.app (op W) (gen_d_s (Sd_t.obj x) W p))) =
        (χe_s.inv.app (G.obj (Sd_t.obj x))).toIso.hom.hom.hom.app (op W)
          (gen_e_s (G.obj (Sd_t.obj x)) W (Gsec (Sd_t.obj x) W p)))
    (hsc_t : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (sc_t.hom.app x).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd_t.obj x) W ((χd_t.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_t x W p))) =
        (χe_t.inv.app (G.obj x)).toIso.hom.hom.hom.app (op W) (gen_e_t (G.obj x) W (Gsec x W p)))
    (hmd : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (scalMul_d.hom.app x).toIso.hom.hom.hom.app (op W)
        ((χd_st.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_st x W p)) =
        (χd_s.inv.app (Sd_t.obj x)).toIso.hom.hom.hom.app (op W)
          (gen_d_s (Sd_t.obj x) W
            ((χd_t.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_t x W p))))
    (hme : ∀ (W : Over U) (p : (G.obj x).torsor.sheaf.obj.obj (op W)),
      (scalMul_e.hom.app (G.obj x)).toIso.hom.hom.hom.app (op W)
        ((χe_st.inv.app (G.obj x)).toIso.hom.hom.hom.app (op W) (gen_e_st (G.obj x) W p)) =
        (χe_s.inv.app (Se_t.obj (G.obj x))).toIso.hom.hom.hom.app (op W)
          (gen_e_s (Se_t.obj (G.obj x)) W
            ((χe_t.inv.app (G.obj x)).toIso.hom.hom.hom.app (op W) (gen_e_t (G.obj x) W p)))) :
    sc_st.hom.app x ≫ scalMul_e.hom.app (G.obj x) =
      G.map (scalMul_d.hom.app x) ≫ sc_s.hom.app (Sd_t.obj x) ≫ Se_s.map (sc_t.hom.app x) := by
  refine sliceQuotient_hom_ext_of_local J A' B' e U
    (fun W => x.torsor.sheaf.obj.obj (op W))
    (sliceQuotient_sections_local J A B d U x)
    (fun W p => Gsec (Sd_st.obj x) W ((χd_st.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_st x W p)))
    (fun W p => ?_)
  change (scalMul_e.hom.app (G.obj x)).toIso.hom.hom.hom.app (op W)
      ((sc_st.hom.app x).toIso.hom.hom.hom.app (op W)
        (Gsec (Sd_st.obj x) W ((χd_st.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_st x W p)))) =
    (Se_s.map (sc_t.hom.app x)).toIso.hom.hom.hom.app (op W)
      ((sc_s.hom.app (Sd_t.obj x)).toIso.hom.hom.hom.app (op W)
        ((G.map (scalMul_d.hom.app x)).toIso.hom.hom.hom.app (op W)
          (Gsec (Sd_st.obj x) W ((χd_st.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_st x W p)))))
  have hnat : (Se_s.map (sc_t.hom.app x)).toIso.hom.hom.hom.app (op W)
      ((χe_s.inv.app (G.obj (Sd_t.obj x))).toIso.hom.hom.hom.app (op W)
        (gen_e_s (G.obj (Sd_t.obj x)) W
          (Gsec (Sd_t.obj x) W ((χd_t.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_t x W p))))) =
      (χe_s.inv.app (Se_t.obj (G.obj x))).toIso.hom.hom.hom.app (op W)
        ((He_s.map (sc_t.hom.app x)).toIso.hom.hom.hom.app (op W)
          (gen_e_s (G.obj (Sd_t.obj x)) W
            (Gsec (Sd_t.obj x) W ((χd_t.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_t x W p))))) := by
    have hn := congrArg (fun k => k.toIso.hom.hom.hom.app (op W)
        (gen_e_s (G.obj (Sd_t.obj x)) W
          (Gsec (Sd_t.obj x) W ((χd_t.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_t x W p)))))
      (χe_s.inv.naturality (sc_t.hom.app x))
    exact hn.symm
  have hgm := hgen_e_s_map (sc_t.hom.app x) W
    (Gsec (Sd_t.obj x) W ((χd_t.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_t x W p)))
  dsimp only [Functor.comp_obj] at hgm
  have hsm := hGmap (scalMul_d.hom.app x) W
    ((χd_st.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d_st x W p))
  dsimp only [Functor.comp_obj] at hsm
  rw [hsc_st W p, hme W (Gsec x W p), hsm, hmd W p, hsc_s W _, hnat, hgm, hsc_t W p]

/-- Local section verification of the restriction-compatibility cell for scalar-action comparison
isomorphisms between two abelian quotient stacks along a site morphism `f : V ⟶ U`. -/
theorem sliceQuotient_scalarCompat_restriction
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {e : A' ⟶ B'}
    {U V : C} (f : V ⟶ U)
    (GU : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' e U)
    (GV : sliceQuotientObjects J A B d V ⥤ sliceQuotientObjects J A' B' e V)
    (natG : QuotientObject.pullbackFunctor J A B d f ⋙ GV ⟶
      GU ⋙ QuotientObject.pullbackFunctor J A' B' e f)
    (GUsec : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (GU.obj x).torsor.sheaf.obj.obj (op W))
    (GVsec : ∀ (x : sliceQuotientObjects J A B d V) (W : Over V),
      x.torsor.sheaf.obj.obj (op W) → (GV.obj x).torsor.sheaf.obj.obj (op W))
    (hGVmap : ∀ {x y : sliceQuotientObjects J A B d V} (u : x ⟶ y) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op W)),
      (GV.map u).toIso.hom.hom.hom.app (op W) (GVsec x W p) =
        GVsec y W (u.toIso.hom.hom.hom.app (op W) p))
    (hGres : ∀ (x : sliceQuotientObjects J A B d U) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
      (natG.app x).toIso.hom.hom.hom.app (op W)
        (GVsec ((QuotientObject.pullbackFunctor J A B d f).obj x) W p) =
        GUsec x ((Over.map f).obj W) p)
    (SdU : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d U)
    (SdV : sliceQuotientObjects J A B d V ⥤ sliceQuotientObjects J A B d V)
    (SeU : sliceQuotientObjects J A' B' e U ⥤ sliceQuotientObjects J A' B' e U)
    (SeV : sliceQuotientObjects J A' B' e V ⥤ sliceQuotientObjects J A' B' e V)
    (HdU : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d U)
    (HdV : sliceQuotientObjects J A B d V ⥤ sliceQuotientObjects J A B d V)
    (HeU : sliceQuotientObjects J A' B' e U ⥤ sliceQuotientObjects J A' B' e U)
    (HeV : sliceQuotientObjects J A' B' e V ⥤ sliceQuotientObjects J A' B' e V)
    (χdU : SdU ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ HdU) (χdV : SdV ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ HdV)
    (χeU : SeU ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ HeU) (χeV : SeV ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ HeV)
    (scU : SdU ⋙ GU ≅ GU ⋙ SeU) (scV : SdV ⋙ GV ≅ GV ⋙ SeV)
    (scalRes_d : SdU ⋙ QuotientObject.pullbackFunctor J A B d f ≅
      QuotientObject.pullbackFunctor J A B d f ⋙ SdV)
    (scalRes_e : SeU ⋙ QuotientObject.pullbackFunctor J A' B' e f ≅
      QuotientObject.pullbackFunctor J A' B' e f ⋙ SeV)
    (ed : HdU ⋙ QuotientObject.pullbackFunctor J A B d f ≅
      QuotientObject.pullbackFunctor J A B d f ⋙ HdV)
    (ee : HeU ⋙ QuotientObject.pullbackFunctor J A' B' e f ≅
      QuotientObject.pullbackFunctor J A' B' e f ⋙ HeV)
    (gen_dU : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (HdU.obj x).torsor.sheaf.obj.obj (op W))
    (gen_dV : ∀ (x : sliceQuotientObjects J A B d V) (W : Over V),
      x.torsor.sheaf.obj.obj (op W) → (HdV.obj x).torsor.sheaf.obj.obj (op W))
    (gen_eU : ∀ (x : sliceQuotientObjects J A' B' e U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → (HeU.obj x).torsor.sheaf.obj.obj (op W))
    (gen_eV : ∀ (x : sliceQuotientObjects J A' B' e V) (W : Over V),
      x.torsor.sheaf.obj.obj (op W) → (HeV.obj x).torsor.sheaf.obj.obj (op W))
    (hgen_eV_map : ∀ {x y : sliceQuotientObjects J A' B' e V} (u : x ⟶ y) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op W)),
      (HeV.map u).toIso.hom.hom.hom.app (op W) (gen_eV x W p) =
        gen_eV y W (u.toIso.hom.hom.hom.app (op W) p))
    (hscU : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (scU.hom.app x).toIso.hom.hom.hom.app (op W)
        (GUsec (SdU.obj x) W ((χdU.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dU x W p))) =
        (χeU.inv.app (GU.obj x)).toIso.hom.hom.hom.app (op W) (gen_eU (GU.obj x) W (GUsec x W p)))
    (hscV : ∀ (x : sliceQuotientObjects J A B d V) (W : Over V) (p : x.torsor.sheaf.obj.obj (op W)),
      (scV.hom.app x).toIso.hom.hom.hom.app (op W)
        (GVsec (SdV.obj x) W ((χdV.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV x W p))) =
        (χeV.inv.app (GV.obj x)).toIso.hom.hom.hom.app (op W) (gen_eV (GV.obj x) W (GVsec x W p)))
    (x : sliceQuotientObjects J A B d U)
    (hed_inv : ∀ (W : Over V) (p : x.torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
      (ed.inv.app x).toIso.hom.hom.hom.app (op W)
        (gen_dV ((QuotientObject.pullbackFunctor J A B d f).obj x) W p) =
        gen_dU x ((Over.map f).obj W) p)
    (hee_inv : ∀ (W : Over V) (p : (GU.obj x).torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
      (ee.inv.app (GU.obj x)).toIso.hom.hom.hom.app (op W)
        (gen_eV ((QuotientObject.pullbackFunctor J A' B' e f).obj (GU.obj x)) W p) =
        gen_eU (GU.obj x) ((Over.map f).obj W) p)
    (hres_d_hom : scalRes_d.hom.app x =
      (QuotientObject.pullbackFunctor J A B d f).map (χdU.hom.app x) ≫
        ed.hom.app x ≫ χdV.inv.app ((QuotientObject.pullbackFunctor J A B d f).obj x))
    (hres_e_hom : scalRes_e.hom.app (GU.obj x) =
      (QuotientObject.pullbackFunctor J A' B' e f).map (χeU.hom.app (GU.obj x)) ≫
        ee.hom.app (GU.obj x) ≫
        χeV.inv.app ((QuotientObject.pullbackFunctor J A' B' e f).obj (GU.obj x))) :
    GV.map (scalRes_d.hom.app x) ≫
        scV.hom.app ((QuotientObject.pullbackFunctor J A B d f).obj x) ≫
        SeV.map (natG.app x) =
      natG.app (SdU.obj x) ≫
        (QuotientObject.pullbackFunctor J A' B' e f).map (scU.hom.app x) ≫
        scalRes_e.hom.app (GU.obj x) := by
  let pb_d := QuotientObject.pullbackFunctor J A B d f
  let pb_e := QuotientObject.pullbackFunctor J A' B' e f
  have hpb_d_sec : ∀ {y z : sliceQuotientObjects J A B d U} (u : y ⟶ z)
      (W : Over V) (p : y.torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
      ((pb_d.map u).toIso.hom.hom.hom.app (op W)) p =
        u.toIso.hom.hom.hom.app (op ((Over.map f).obj W)) p := fun u W p =>
    congrArg (fun k => k.hom.app (op W) p) (QuotientObject.pullbackFunctor_map_hom J A B d f u)
  have hpb_e_sec : ∀ {y z : sliceQuotientObjects J A' B' e U} (u : y ⟶ z)
      (W : Over V) (p : y.torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
      ((pb_e.map u).toIso.hom.hom.hom.app (op W)) p =
        u.toIso.hom.hom.hom.app (op ((Over.map f).obj W)) p := fun u W p =>
    congrArg (fun k => k.hom.app (op W) p) (QuotientObject.pullbackFunctor_map_hom J A' B' e f u)
  refine sliceQuotient_hom_ext_of_local J A' B' e V
    (fun W => (pb_d.obj x).torsor.sheaf.obj.obj (op W))
    (sliceQuotient_sections_local J A B d V (pb_d.obj x))
    (fun W p => GVsec (pb_d.obj (SdU.obj x)) W
      ((pb_d.map (χdU.inv.app x)).toIso.hom.hom.hom.app (op W)
        ((ed.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV (pb_d.obj x) W p))))
    (fun W p => ?_)
  have hL1 : (scalRes_d.hom.app x).toIso.hom.hom.hom.app (op W)
      ((pb_d.map (χdU.inv.app x)).toIso.hom.hom.hom.app (op W)
        ((ed.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV (pb_d.obj x) W p))) =
      (χdV.inv.app (pb_d.obj x)).toIso.hom.hom.hom.app (op W) (gen_dV (pb_d.obj x) W p) := by
    rw [hres_d_hom]
    change (χdV.inv.app (pb_d.obj x)).toIso.hom.hom.hom.app (op W)
      ((ed.hom.app x).toIso.hom.hom.hom.app (op W)
        ((pb_d.map (χdU.hom.app x)).toIso.hom.hom.hom.app (op W)
          ((pb_d.map (χdU.inv.app x)).toIso.hom.hom.hom.app (op W)
            ((ed.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV (pb_d.obj x) W p))))) = _
    have h1 : (pb_d.map (χdU.hom.app x)).toIso.hom.hom.hom.app (op W)
        ((pb_d.map (χdU.inv.app x)).toIso.hom.hom.hom.app (op W)
          ((ed.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV (pb_d.obj x) W p))) =
        (ed.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV (pb_d.obj x) W p) := by
      have hc : pb_d.map (χdU.inv.app x) ≫ pb_d.map (χdU.hom.app x) = 𝟙 _ := by
        rw [← pb_d.map_comp, χdU.inv_hom_id_app x, pb_d.map_id]
      change ((pb_d.map (χdU.inv.app x) ≫ pb_d.map (χdU.hom.app x)).toIso.hom.hom.hom.app (op W)) _ = _
      rw [hc]; rfl
    rw [h1]
    have h2 : (ed.hom.app x).toIso.hom.hom.hom.app (op W)
        ((ed.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV (pb_d.obj x) W p)) =
        gen_dV (pb_d.obj x) W p := by
      change ((ed.inv.app x ≫ ed.hom.app x).toIso.hom.hom.hom.app (op W)) _ = _
      rw [ed.inv_hom_id_app x]; rfl
    rw [h2]
  have hL :
      ((SeV.map (natG.app x)).toIso.hom.hom.hom.app (op W))
        (((scV.hom.app (pb_d.obj x)).toIso.hom.hom.hom.app (op W))
          (((GV.map (scalRes_d.hom.app x)).toIso.hom.hom.hom.app (op W))
            (GVsec (pb_d.obj (SdU.obj x)) W
              ((pb_d.map (χdU.inv.app x)).toIso.hom.hom.hom.app (op W)
                ((ed.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV (pb_d.obj x) W p)))))) =
      (χeV.inv.app (pb_e.obj (GU.obj x))).toIso.hom.hom.hom.app (op W)
        (gen_eV (pb_e.obj (GU.obj x)) W (GUsec x ((Over.map f).obj W) p)) := by
    have hsm := hGVmap (scalRes_d.hom.app x) W
      ((pb_d.map (χdU.inv.app x)).toIso.hom.hom.hom.app (op W)
        ((ed.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV (pb_d.obj x) W p)))
    dsimp only [Functor.comp_obj] at hsm
    have hnat : (SeV.map (natG.app x)).toIso.hom.hom.hom.app (op W)
        ((χeV.inv.app (GV.obj (pb_d.obj x))).toIso.hom.hom.hom.app (op W)
          (gen_eV (GV.obj (pb_d.obj x)) W (GVsec (pb_d.obj x) W p))) =
        (χeV.inv.app (pb_e.obj (GU.obj x))).toIso.hom.hom.hom.app (op W)
          ((HeV.map (natG.app x)).toIso.hom.hom.hom.app (op W)
            (gen_eV (GV.obj (pb_d.obj x)) W (GVsec (pb_d.obj x) W p))) := by
      have hn := congrArg (fun k => k.toIso.hom.hom.hom.app (op W)
          (gen_eV (GV.obj (pb_d.obj x)) W (GVsec (pb_d.obj x) W p)))
        (χeV.inv.naturality (natG.app x))
      exact hn.symm
    have hgm := hgen_eV_map (natG.app x) W (GVsec (pb_d.obj x) W p)
    dsimp only [Functor.comp_obj] at hgm
    rw [hsm, hL1, hscV (pb_d.obj x) W p, hnat, hgm, hGres x W p]
  have hR :
      ((scalRes_e.hom.app (GU.obj x)).toIso.hom.hom.hom.app (op W))
        (((pb_e.map (scU.hom.app x)).toIso.hom.hom.hom.app (op W))
          (((natG.app (SdU.obj x)).toIso.hom.hom.hom.app (op W))
            (GVsec (pb_d.obj (SdU.obj x)) W
              ((pb_d.map (χdU.inv.app x)).toIso.hom.hom.hom.app (op W)
                ((ed.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV (pb_d.obj x) W p)))))) =
      (χeV.inv.app (pb_e.obj (GU.obj x))).toIso.hom.hom.hom.app (op W)
        (gen_eV (pb_e.obj (GU.obj x)) W (GUsec x ((Over.map f).obj W) p)) := by
    have hp1 := hpb_d_sec (χdU.inv.app x) W
      ((ed.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV (pb_d.obj x) W p))
    dsimp only [Functor.comp_obj, Functor.id_obj] at hp1
    have hp2 := hpb_e_sec (scU.hom.app x) W
      (GUsec (SdU.obj x) ((Over.map f).obj W)
        ((χdU.inv.app x).toIso.hom.hom.hom.app (op ((Over.map f).obj W))
          (gen_dU x ((Over.map f).obj W) p)))
    dsimp only [Functor.comp_obj] at hp2
    rw [hp1, hed_inv W p, hGres (SdU.obj x) W _, hp2, hscU x ((Over.map f).obj W) p, hres_e_hom]
    change (χeV.inv.app (pb_e.obj (GU.obj x))).toIso.hom.hom.hom.app (op W)
      ((ee.hom.app (GU.obj x)).toIso.hom.hom.hom.app (op W)
        ((pb_e.map (χeU.hom.app (GU.obj x))).toIso.hom.hom.hom.app (op W)
          ((χeU.inv.app (GU.obj x)).toIso.hom.hom.hom.app (op ((Over.map f).obj W))
            (gen_eU (GU.obj x) ((Over.map f).obj W) (GUsec x ((Over.map f).obj W) p))))) = _
    have hp3 := hpb_e_sec (χeU.hom.app (GU.obj x)) W
      ((χeU.inv.app (GU.obj x)).toIso.hom.hom.hom.app (op ((Over.map f).obj W))
        (gen_eU (GU.obj x) ((Over.map f).obj W) (GUsec x ((Over.map f).obj W) p)))
    dsimp only [Functor.comp_obj, Functor.id_obj] at hp3
    rw [hp3]
    have hinv : (χeU.hom.app (GU.obj x)).toIso.hom.hom.hom.app (op ((Over.map f).obj W))
        ((χeU.inv.app (GU.obj x)).toIso.hom.hom.hom.app (op ((Over.map f).obj W))
          (gen_eU (GU.obj x) ((Over.map f).obj W) (GUsec x ((Over.map f).obj W) p))) =
        gen_eU (GU.obj x) ((Over.map f).obj W) (GUsec x ((Over.map f).obj W) p) := by
      change ((χeU.inv.app (GU.obj x) ≫ χeU.hom.app (GU.obj x)).toIso.hom.hom.hom.app
        (op ((Over.map f).obj W))) _ = _
      rw [χeU.inv_hom_id_app (GU.obj x)]; rfl
    rw [hinv, ← hee_inv W (GUsec x ((Over.map f).obj W) p)]
    have hinv2 : (ee.hom.app (GU.obj x)).toIso.hom.hom.hom.app (op W)
        ((ee.inv.app (GU.obj x)).toIso.hom.hom.hom.app (op W)
          (gen_eV (pb_e.obj (GU.obj x)) W (GUsec x ((Over.map f).obj W) p))) =
        gen_eV (pb_e.obj (GU.obj x)) W (GUsec x ((Over.map f).obj W) p) := by
      change ((ee.inv.app (GU.obj x) ≫ ee.hom.app (GU.obj x)).toIso.hom.hom.hom.app (op W)) _ = _
      rw [ee.inv_hom_id_app (GU.obj x)]; rfl
    rw [hinv2]
  exact hL.trans hR.symm

section ScalarCompatSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w})
  (hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {M₀ M₁ : SheafOfModules.{w} (⟨_, hORing⟩ : Sheaf J RingCat.{w})} (d : M₀ ⟶ M₁)

/-- Evaluating the unit scalar comparison on the transferred generator class `[p, 0]` recovers `p`. -/
theorem quotientScalarCompat_one_gen (U : C)
    (comm : ∀ s : O.obj.obj (op U),
      (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) ≫
          _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d))
    (scalar : O.obj.obj (op U) →
      sliceQuotientObjects J ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U ⥤
      sliceQuotientObjects J ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (χ : ∀ s, scalar s ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M₀ U s)
      (_root_.SheafOfModules.sliceSMul M₁ U s) (comm s))
    (scalarOne : scalar 1 ≅ 𝟭 _)
    (h1 : QuotientScalarOperationComparison.one O hORing d U comm (𝟭 _) scalar χ scalarOne)
    (x : sliceQuotientObjects J ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((scalarOne.hom.app x).toIso.hom.hom.hom.app (op W))
        (((χ 1).inv.app x).toIso.hom.hom.hom.app (op W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (_root_.SheafOfModules.sliceSMul M₀ U 1))).hom.app (op W) p)) = p := by
  rw [quotientScalarOperationComparison_one_def] at h1
  obtain ⟨eq_d, h1_d⟩ := h1
  let dU := (J.overPullback AddCommGrpCat U).map
    ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)
  let ιd := (QuotientObject.pushforward_coherence (J := J.over U)).choose dU
  have h1x : scalarOne.hom.app x =
      (χ 1).hom.app x ≫ (eqToIso eq_d).hom.app x ≫ ιd.hom.app x := by
    have h := (h1_d x).symm
    dsimp only [Functor.id_obj, Functor.id_map, Iso.trans_hom, NatTrans.comp_app] at h
    exact h
  rw [h1x]
  change (ιd.hom.app x).toIso.hom.hom.hom.app (op W)
    (((eqToIso eq_d).hom.app x).toIso.hom.hom.hom.app (op W)
      (((χ 1).hom.app x).toIso.hom.hom.hom.app (op W)
        (((χ 1).inv.app x).toIso.hom.hom.hom.app (op W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (_root_.SheafOfModules.sliceSMul M₀ U 1))).hom.app (op W) p)))) = p
  have hinv : ((χ 1).hom.app x).toIso.hom.hom.hom.app (op W)
      (((χ 1).inv.app x).toIso.hom.hom.hom.app (op W)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U 1))).hom.app (op W) p)) =
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M₀ U 1))).hom.app (op W) p := by
    change (((χ 1).inv.app x ≫ (χ 1).hom.app x).toIso.hom.hom.hom.app (op W)) _ = _
    rw [(χ 1).inv_hom_id_app x]; rfl
  have heq := SmoothAmbientConeQuotient.eqToIso_pushforward_app_toMap
    (sliceSMul_one M₀ U) (sliceSMul_one M₁ U) (comm 1) _ eq_d x W p
  have hι := (Classical.choose_spec (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J.over U)))).2.2.2.2.1 dU x W p
  refine (congrArg ((ιd.hom.app x).toIso.hom.hom.hom.app (op W))
    ((congrArg (((eqToIso eq_d).hom.app x).toIso.hom.hom.hom.app (op W)) hinv).trans heq)).trans ?_
  rw [← hι]
  exact congrArg (fun k => k.toIso.hom.hom.hom.app (op W) p) (ιd.inv_hom_id_app x)

/-- Evaluating the multiplication scalar comparison on the transferred generator class `[p, 0]`
for `s * t` yields the iterated transferred generator class for `s` and `t`. -/
theorem quotientScalarCompat_mul_gen (U : C)
    (comm : ∀ s : O.obj.obj (op U),
      (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) ≫
          _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d))
    (scalar : O.obj.obj (op U) →
      sliceQuotientObjects J ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U ⥤
      sliceQuotientObjects J ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (χ : ∀ s, scalar s ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M₀ U s)
      (_root_.SheafOfModules.sliceSMul M₁ U s) (comm s))
    (scalarMul : ∀ s t, scalar (s * t) ≅ scalar t ⋙ scalar s)
    (hm : QuotientScalarOperationComparison.mul O hORing d U comm (𝟭 _) scalar χ scalarMul)
    (s t : O.obj.obj (op U))
    (x : sliceQuotientObjects J ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((scalarMul s t).hom.app x).toIso.hom.hom.hom.app (op W)
        (((χ (s * t)).inv.app x).toIso.hom.hom.hom.app (op W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (_root_.SheafOfModules.sliceSMul M₀ U (s * t)))).hom.app (op W) p)) =
      ((χ s).inv.app ((scalar t).obj x)).toIso.hom.hom.hom.app (op W)
        ((((scalar t).obj x).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U s))).hom.app (op W)
          (((χ t).inv.app x).toIso.hom.hom.hom.app (op W)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M₀ U t))).hom.app (op W) p))) := by
  rw [quotientScalarOperationComparison_mul_def] at hm
  obtain ⟨eq_d, hm_d⟩ := hm s t
  let hs := QuotientObject.pushforward (J := J.over U)
    (_root_.SheafOfModules.sliceSMul M₀ U s) (_root_.SheafOfModules.sliceSMul M₁ U s) (comm s)
  let cd := (QuotientObject.pushforward_coherence (J := J.over U)).choose_spec.choose
    (_root_.SheafOfModules.sliceSMul M₀ U t) (_root_.SheafOfModules.sliceSMul M₁ U t) (comm t)
    (_root_.SheafOfModules.sliceSMul M₀ U s) (_root_.SheafOfModules.sliceSMul M₁ U s) (comm s)
  have hm' : (scalarMul s t).hom.app x ≫
      ((χ s).hom.app ((scalar t).obj x) ≫ hs.map ((χ t).hom.app x)) =
    (χ (s * t)).hom.app x ≫ (eqToIso eq_d).hom.app x ≫ cd.hom.app x := by
    have h := (hm_d x).symm
    dsimp only [Functor.id_obj, Functor.id_map, Iso.trans_hom, NatTrans.comp_app] at h
    exact h
  have hcancel : ((χ s).hom.app ((scalar t).obj x) ≫ hs.map ((χ t).hom.app x)) ≫
      (hs.map ((χ t).inv.app x) ≫ (χ s).inv.app ((scalar t).obj x)) =
      𝟙 ((scalar t ⋙ scalar s).obj x) := by
    rw [Category.assoc, ← hs.map_comp_assoc, (χ t).hom_inv_id_app x]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [hs.map_id, Category.id_comp]
    exact (χ s).hom_inv_id_app ((scalar t).obj x)
  have hmx : (scalarMul s t).hom.app x =
      (χ (s * t)).hom.app x ≫ (eqToIso eq_d).hom.app x ≫ cd.hom.app x ≫
        hs.map ((χ t).inv.app x) ≫ (χ s).inv.app ((scalar t).obj x) := by
    calc
      (scalarMul s t).hom.app x
        = (scalarMul s t).hom.app x ≫ 𝟙 ((scalar t ⋙ scalar s).obj x) := (Category.comp_id _).symm
      _ = ((scalarMul s t).hom.app x ≫
            ((χ s).hom.app ((scalar t).obj x) ≫ hs.map ((χ t).hom.app x))) ≫
            (hs.map ((χ t).inv.app x) ≫ (χ s).inv.app ((scalar t).obj x)) := by
          rw [← hcancel]; simp only [Category.assoc]
      _ = _ := by
          rw [hm']
          simp only [Category.assoc]
  rw [hmx]
  change ((χ s).inv.app ((scalar t).obj x)).toIso.hom.hom.hom.app (op W)
    ((hs.map ((χ t).inv.app x)).toIso.hom.hom.hom.app (op W)
      ((cd.hom.app x).toIso.hom.hom.hom.app (op W)
        (((eqToIso eq_d).hom.app x).toIso.hom.hom.hom.app (op W)
          (((χ (s * t)).hom.app x).toIso.hom.hom.hom.app (op W)
            (((χ (s * t)).inv.app x).toIso.hom.hom.hom.app (op W)
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul M₀ U (s * t)))).hom.app (op W) p)))))) = _
  have hinv : ((χ (s * t)).hom.app x).toIso.hom.hom.hom.app (op W)
      (((χ (s * t)).inv.app x).toIso.hom.hom.hom.app (op W)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U (s * t)))).hom.app (op W) p)) =
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M₀ U (s * t)))).hom.app (op W) p := by
    change (((χ (s * t)).inv.app x ≫ (χ (s * t)).hom.app x).toIso.hom.hom.hom.app (op W)) _ = _
    rw [(χ (s * t)).inv_hom_id_app x]; rfl
  have heq := SmoothAmbientConeQuotient.eqToIso_pushforward_app_toMap
    (sliceSMul_mul M₀ U s t) (sliceSMul_mul M₁ U s t) (comm (s * t)) _ eq_d x W p
  have hc := (Classical.choose_spec (Classical.choose_spec
    (QuotientObject.pushforward_coherence (J := J.over U)))).2.2.2.2.2
    (_root_.SheafOfModules.sliceSMul M₀ U t) (_root_.SheafOfModules.sliceSMul M₁ U t) (comm t)
    (_root_.SheafOfModules.sliceSMul M₀ U s) (_root_.SheafOfModules.sliceSMul M₁ U s) (comm s)
    x W p 0 0
  simp only [ofAdd_zero, map_one, one_smul, map_zero, add_zero] at hc
  have hstep : (cd.hom.app x).toIso.hom.hom.hom.app (op W)
      (((eqToIso eq_d).hom.app x).toIso.hom.hom.hom.app (op W)
        (((χ (s * t)).hom.app x).toIso.hom.hom.hom.app (op W)
          (((χ (s * t)).inv.app x).toIso.hom.hom.hom.app (op W)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M₀ U (s * t)))).hom.app (op W) p)))) =
      (((QuotientObject.pushforward (J := J.over U) (_root_.SheafOfModules.sliceSMul M₀ U t)
          (_root_.SheafOfModules.sliceSMul M₁ U t) (comm t)).obj x).torsor.toMap
        ((abelianSheafToGrpSheaf (J.over U)).map (_root_.SheafOfModules.sliceSMul M₀ U s))).hom.app
        (op W) ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U t))).hom.app (op W) p) := by
    refine (congrArg ((cd.hom.app x).toIso.hom.hom.hom.app (op W))
      ((congrArg (((eqToIso eq_d).hom.app x).toIso.hom.hom.hom.app (op W)) hinv).trans heq)).trans ?_
    rw [← hc]
    change ((cd.inv.app x ≫ cd.hom.app x).toIso.hom.hom.hom.app (op W)) _ = _
    rw [cd.inv_hom_id_app x]; rfl
  have hmap : (hs.map ((χ t).inv.app x)).toIso.hom =
      ((χ t).inv.app x).pushforwardCarrierMap (_root_.SheafOfModules.sliceSMul M₀ U s) :=
    QuotientObject.pushforward_map_hom (J := J.over U) _ _ _ ((χ t).inv.app x)
  have hgenmap : (hs.map ((χ t).inv.app x)).toIso.hom.hom.hom.app (op W)
      ((((QuotientObject.pushforward (J := J.over U) (_root_.SheafOfModules.sliceSMul M₀ U t)
          (_root_.SheafOfModules.sliceSMul M₁ U t) (comm t)).obj x).torsor.toMap
        ((abelianSheafToGrpSheaf (J.over U)).map (_root_.SheafOfModules.sliceSMul M₀ U s))).hom.app
        (op W) ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U t))).hom.app (op W) p)) =
      (((scalar t).obj x).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M₀ U s))).hom.app (op W)
        (((χ t).inv.app x).toIso.hom.hom.hom.app (op W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (_root_.SheafOfModules.sliceSMul M₀ U t))).hom.app (op W) p)) := by
    rw [hmap]
    have hpm := congrArg (fun k => k.hom.app (op W)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U t))).hom.app (op W) p))
      (QuotientIso.pushforwardCarrierMap_toMap (J := J.over U)
        (_root_.SheafOfModules.sliceSMul M₀ U s) ((χ t).inv.app x))
    exact hpm
  exact congrArg (((χ s).inv.app ((scalar t).obj x)).toIso.hom.hom.hom.app (op W))
    ((congrArg ((hs.map ((χ t).inv.app x)).toIso.hom.hom.hom.app (op W)) hstep).trans hgenmap)

/-- Evaluating the zero scalar comparison on the transferred generator class `[p, 0]` for `0`
yields the chosen left unit section of the Picard unit object. -/
theorem quotientScalarCompat_zero_gen (U : C)
    (comm : ∀ s : O.obj.obj (op U),
      (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) ≫
          _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d))
    (scalar : O.obj.obj (op U) →
      sliceQuotientObjects J ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U ⥤
      sliceQuotientObjects J ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (χ : ∀ s, scalar s ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M₀ U s)
      (_root_.SheafOfModules.sliceSMul M₁ U s) (comm s)) :
    letI : MonoidalCategory (sliceQuotientObjects J
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U) :=
      quotientPicardMonoidal J
        (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩
    ∀ {mId : (𝟭 (sliceQuotientObjects J
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)).Monoidal}
      (scalarZero : scalar 0 ≅ 𝟙_ _)
      (_ : QuotientScalarOperationComparison.zero O hORing d U comm (𝟭 _) scalar χ
        mId scalarZero)
      (_ : @Functor.OplaxMonoidal.η _ _ _ _ _ _ (𝟭 _) mId.toOplaxMonoidal = 𝟙 (𝟙_ _))
      (x : sliceQuotientObjects J ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
      (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      ((scalarZero.hom.app x).toIso.hom.hom.hom.app (op W))
          (((χ 0).inv.app x).toIso.hom.hom.hom.app (op W)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M₀ U 0))).hom.app (op W) p)) =
        (((abelianQuotientStack_picardStructure J
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)).choose_spec.choose_spec.choose_spec.1
          U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
          (abelianSheafToGrpSheafObjEquiv
            (((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀).over U)
            (op W) (Multiplicative.ofAdd 0)) := by
  letI : MonoidalCategory (sliceQuotientObjects J
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U) :=
    quotientPicardMonoidal J
      (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩
  intro mId scalarZero h0 hηId x W p
  rw [quotientScalarOperationComparison_zero_def] at h0
  obtain ⟨eq_d, κ_d, z_d, hκ_d, hz_d, h0_d⟩ := h0
  have h0x : scalarZero.hom.app x =
      (χ 0).hom.app x ≫ ((eqToIso eq_d ≪≫ κ_d).hom.app x ≫ z_d.hom) := by
    have h := (h0_d x).symm
    change (𝟭 _).map (scalarZero.hom.app x) ≫
        @Functor.OplaxMonoidal.η _ _ _ _ _ _ (𝟭 _) mId.toOplaxMonoidal = _ at h
    rw [hηId] at h
    dsimp only [Functor.id_obj, Functor.id_map] at h
    exact (Category.comp_id _).symm.trans h
  rw [h0x]
  change z_d.hom.toIso.hom.hom.hom.app (op W)
    ((κ_d.hom.app x).toIso.hom.hom.hom.app (op W)
      (((eqToIso eq_d).hom.app x).toIso.hom.hom.hom.app (op W)
        (((χ 0).hom.app x).toIso.hom.hom.hom.app (op W)
          (((χ 0).inv.app x).toIso.hom.hom.hom.app (op W)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M₀ U 0))).hom.app (op W) p))))) = _
  have hinv : ((χ 0).hom.app x).toIso.hom.hom.hom.app (op W)
      (((χ 0).inv.app x).toIso.hom.hom.hom.app (op W)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U 0))).hom.app (op W) p)) =
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M₀ U 0))).hom.app (op W) p := by
    change (((χ 0).inv.app x ≫ (χ 0).hom.app x).toIso.hom.hom.hom.app (op W)) _ = _
    rw [(χ 0).inv_hom_id_app x]; rfl
  have heq := SmoothAmbientConeQuotient.eqToIso_pushforward_app_toMap
    (sliceSMul_zero M₀ U) (sliceSMul_zero M₁ U) (comm 0) _ eq_d x W p
  refine (congrArg (z_d.hom.toIso.hom.hom.hom.app (op W))
    ((congrArg ((κ_d.hom.app x).toIso.hom.hom.hom.app (op W))
      ((congrArg (((eqToIso eq_d).hom.app x).toIso.hom.hom.hom.app (op W)) hinv).trans heq)).trans
      (hκ_d x W p))).trans ?_
  rw [hz_d]
  let e0 := (trivialQuotientObject_exists J
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U 0).choose_spec.choose
  have htriv : e0.inv.hom.hom.app (op W) (e0.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv
        (((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀).over U)
        (op W) (Multiplicative.ofAdd 0))) =
      abelianSheafToGrpSheafObjEquiv
        (((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀).over U)
        (op W) (Multiplicative.ofAdd 0) := by
    change ((e0.hom ≫ e0.inv).hom.hom.app (op W)) _ = _
    rw [e0.hom_inv_id]; rfl
  exact congrArg (((abelianQuotientStack_picardStructure J _ _ _).choose_spec.choose_spec.choose_spec.1
      U).2.2.2.1.choose.iso.hom.hom.hom.app (op W)) htriv

/-- If `χ : S ⋙ 𝟭 C ≅ 𝟭 C ⋙ H` is a monoidal natural isomorphism with respect to a monoidal
structure `mId` on `𝟭 C` whose lax unit is `𝟙 (𝟙_ C)`, then `η S = χ.hom.app (𝟙_ C) ≫ η H`. -/
theorem oplaxMonoidal_eta_eq_of_isMonoidal_comp_id
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {S H : C ⥤ C} [S.Monoidal] [H.Monoidal]
    (mId : (𝟭 C).Monoidal)
    (hεId : @Functor.LaxMonoidal.ε C _ _ C _ _ (𝟭 C) mId.toLaxMonoidal = 𝟙 (𝟙_ C))
    (χ : S ⋙ 𝟭 C ≅ 𝟭 C ⋙ H)
    (hχ : @NatTrans.IsMonoidal C _ _ C _ _ (S ⋙ 𝟭 C) (𝟭 C ⋙ H) χ.hom
      (@Functor.LaxMonoidal.comp C _ _ C _ _ C _ _ S (𝟭 C) _ mId.toLaxMonoidal)
      (@Functor.LaxMonoidal.comp C _ _ C _ _ C _ _ (𝟭 C) H mId.toLaxMonoidal _)) :
    Functor.OplaxMonoidal.η S = χ.hom.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η H := by
  have hu := @NatTrans.IsMonoidal.unit C _ _ C _ _ (S ⋙ 𝟭 C) (𝟭 C ⋙ H) χ.hom
    (@Functor.LaxMonoidal.comp C _ _ C _ _ C _ _ S (𝟭 C) _ mId.toLaxMonoidal)
    (@Functor.LaxMonoidal.comp C _ _ C _ _ C _ _ (𝟭 C) H mId.toLaxMonoidal _)
    hχ
  change (@Functor.LaxMonoidal.ε C _ _ C _ _ (𝟭 C) mId.toLaxMonoidal ≫
      (𝟭 C).map (Functor.LaxMonoidal.ε S)) ≫ χ.hom.app (𝟙_ C) =
    Functor.LaxMonoidal.ε H ≫
      H.map (@Functor.LaxMonoidal.ε C _ _ C _ _ (𝟭 C) mId.toLaxMonoidal) at hu
  rw [hεId] at hu
  dsimp only [Functor.id_map] at hu
  rw [Category.id_comp, H.map_id, Category.comp_id] at hu
  calc
    Functor.OplaxMonoidal.η S
      = Functor.OplaxMonoidal.η S ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = Functor.OplaxMonoidal.η S ≫ (Functor.LaxMonoidal.ε H ≫ Functor.OplaxMonoidal.η H) := by
        rw [Functor.Monoidal.ε_η H]
    _ = (Functor.OplaxMonoidal.η S ≫ Functor.LaxMonoidal.ε S) ≫
          χ.hom.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η H := by
        rw [← hu]; simp only [Category.assoc]
    _ = _ := by rw [Functor.Monoidal.η_ε S, Category.id_comp]

/-- The lax unit of a `cast`-transported identity monoidal functor along a self-equality of
monoidal structures is the identity morphism on the monoidal unit. -/
theorem cast_monoidal_id_ε
    {C : Type u} [Category.{v} C] {M : MonoidalCategory C} (h : M = M) :
    letI : MonoidalCategory C := M
    @Functor.LaxMonoidal.ε C _ M C _ M (𝟭 C)
      (cast (congrArg (fun m' => @Functor.Monoidal C _ m' C _ M (𝟭 C)) h.symm)
        (inferInstance : (𝟭 C).Monoidal)).toLaxMonoidal = 𝟙 (𝟙_ C) := by
  letI : MonoidalCategory C := M
  rw [cast_eq]
  rfl

/-- The oplax unit of a `cast`-transported identity monoidal functor along a self-equality of
monoidal structures is the identity morphism on the monoidal unit. -/
theorem cast_monoidal_id_η
    {C : Type u} [Category.{v} C] {M : MonoidalCategory C} (h : M = M) :
    letI : MonoidalCategory C := M
    @Functor.OplaxMonoidal.η C _ M C _ M (𝟭 C)
      (cast (congrArg (fun m' => @Functor.Monoidal C _ m' C _ M (𝟭 C)) h.symm)
        (inferInstance : (𝟭 C).Monoidal)).toOplaxMonoidal = 𝟙 (𝟙_ C) := by
  letI : MonoidalCategory C := M
  rw [cast_eq]
  rfl

/-- Evaluating the oplax unit of the quotient pushforward along scalar multiplication by `s` on the
transferred generator class of the chosen left unit section recovers that left unit section. -/
theorem quotientScalarCompat_eta_gen (U : C) (s : O.obj.obj (op U))
    (comm : (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) ≫
          _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d))
    (W : Over U) :
    letI : MonoidalCategory (sliceQuotientObjects J
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U) :=
      quotientPicardMonoidal J
        (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩
    let h := QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M₀ U s)
      (_root_.SheafOfModules.sliceSMul M₁ U s) comm
    letI : h.Monoidal :=
      (QuotientObject.pushforward_local_additive
        (d := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)
        (d' := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U
        (_root_.SheafOfModules.sliceSMul M₀ U s) (_root_.SheafOfModules.sliceSMul M₀ U s)
        (_root_.SheafOfModules.sliceSMul M₁ U s) (_root_.SheafOfModules.sliceSMul M₁ U s)
        comm comm).1.choose.toMonoidal
    let unitSec :=
      (((abelianQuotientStack_picardStructure J
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)).choose_spec.choose_spec.choose_spec.1
        U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
        (abelianSheafToGrpSheafObjEquiv
          (((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀).over U)
          (op W) (Multiplicative.ofAdd 0))
    (Functor.OplaxMonoidal.η h).toIso.hom.hom.hom.app (op W)
      (((𝟙_ (sliceQuotientObjects J
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)).torsor.toMap
        ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U s))).hom.app (op W) unitSec) = unitSec := by
  letI : MonoidalCategory (sliceQuotientObjects J
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U) :=
    quotientPicardMonoidal J
      (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩
  let h := QuotientObject.pushforward (J := J.over U)
    (_root_.SheafOfModules.sliceSMul M₀ U s) (_root_.SheafOfModules.sliceSMul M₁ U s) comm
  letI hmon_h : h.Monoidal :=
    (QuotientObject.pushforward_local_additive
      (d := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)
      (d' := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U
      (_root_.SheafOfModules.sliceSMul M₀ U s) (_root_.SheafOfModules.sliceSMul M₀ U s)
      (_root_.SheafOfModules.sliceSMul M₁ U s) (_root_.SheafOfModules.sliceSMul M₁ U s)
      comm comm).1.choose.toMonoidal
  let unitSpec := ((abelianQuotientStack_picardStructure J
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)).choose_spec.choose_spec.choose_spec.1
    U).2.2.2.1
  let unitSec := unitSpec.choose.iso.hom.hom.hom.app (op W)
    (abelianSheafToGrpSheafObjEquiv
      (((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀).over U)
      (op W) (Multiplicative.ofAdd 0))
  have hunit : ∀ (y : sliceQuotientObjects J
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
      (q : y.torsor.sheaf.obj.obj (op W)),
      (λ_ y).hom.toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J _ _ _ U _ y W unitSec q) = q := by
    intro y q
    rw [quotientPicardSection_eq_choose]
    exact (unitSpec.choose_spec y W q).1
  refine sliceQuotient_monoidal_eta_section h
    (fun x W p => (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
      (_root_.SheafOfModules.sliceSMul M₀ U s))).hom.app (op W) p)
    (fun {x y} f W p => by
      have hmap : (h.map f).toIso.hom =
          f.pushforwardCarrierMap (_root_.SheafOfModules.sliceSMul M₀ U s) :=
        QuotientObject.pushforward_map_hom (J := J.over U) _ _ _ f
      rw [hmap]
      exact congrArg (fun k => k.hom.app (op W) p)
        (QuotientIso.pushforwardCarrierMap_toMap (J := J.over U)
          (_root_.SheafOfModules.sliceSMul M₀ U s) f))
    (fun x y W p q => by
      have hsp := (QuotientObject.pushforward_local_additive
        (d := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)
        (d' := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U
        (_root_.SheafOfModules.sliceSMul M₀ U s) (_root_.SheafOfModules.sliceSMul M₀ U s)
        (_root_.SheafOfModules.sliceSMul M₁ U s) (_root_.SheafOfModules.sliceSMul M₁ U s)
        comm comm).1.choose_spec x y W p q 0 0
      have hz : Multiplicative.ofAdd
          (0 : (((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀).over U).obj.obj
            (op W)) = 1 := rfl
      simpa only [zero_add, hz, map_one, one_smul] using hsp)
    W unitSec hunit unitSec hunit

/-- Combining `oplaxMonoidal_eta_eq_of_isMonoidal_comp_id` and `quotientScalarCompat_eta_gen`,
evaluating the oplax unit of a scalar endofunctor `S` on the `χ⁻¹`-image of the transferred
generator class of the chosen left unit section recovers that left unit section. -/
theorem quotientScalarCompat_eta_section (U : C) (s : O.obj.obj (op U))
    (comm : (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) ≫
          _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) :
    letI : MonoidalCategory (sliceQuotientObjects J
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U) :=
      quotientPicardMonoidal J
        (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩
    letI hmon_h : (QuotientObject.pushforward (J := J.over U)
        (_root_.SheafOfModules.sliceSMul M₀ U s)
        (_root_.SheafOfModules.sliceSMul M₁ U s) comm).Monoidal :=
      (QuotientObject.pushforward_local_additive
        (d := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)
        (d' := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U
        (_root_.SheafOfModules.sliceSMul M₀ U s) (_root_.SheafOfModules.sliceSMul M₀ U s)
        (_root_.SheafOfModules.sliceSMul M₁ U s) (_root_.SheafOfModules.sliceSMul M₁ U s)
        comm comm).1.choose.toMonoidal
    ∀ (S : sliceQuotientObjects J
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U ⥤
        sliceQuotientObjects J
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
      [S.Monoidal]
      {mId : (𝟭 _).Monoidal}
      (χ : S ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ QuotientObject.pushforward (J := J.over U)
        (_root_.SheafOfModules.sliceSMul M₀ U s)
        (_root_.SheafOfModules.sliceSMul M₁ U s) comm)
      (_ : @NatTrans.IsMonoidal _ _ _ _ _ _ (S ⋙ 𝟭 _)
        (𝟭 _ ⋙ QuotientObject.pushforward (J := J.over U)
          (_root_.SheafOfModules.sliceSMul M₀ U s)
          (_root_.SheafOfModules.sliceSMul M₁ U s) comm)
        χ.hom
        (@Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ _ S (𝟭 _) _ mId.toLaxMonoidal)
        (@Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ _ (𝟭 _) _ mId.toLaxMonoidal hmon_h.toLaxMonoidal))
      (_ : @Functor.LaxMonoidal.ε _ _ _ _ _ _ (𝟭 _) mId.toLaxMonoidal = 𝟙 (𝟙_ _))
      (W : Over U),
      (Functor.OplaxMonoidal.η S).toIso.hom.hom.hom.app (op W)
        ((χ.inv.app (𝟙_ (sliceQuotientObjects J
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U))).toIso.hom.hom.hom.app (op W)
          (((𝟙_ (sliceQuotientObjects J
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)).torsor.toMap
              ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul M₀ U s))).hom.app (op W)
            ((((abelianQuotientStack_picardStructure J
                ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
                ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
                ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)).choose_spec.choose_spec.choose_spec.1
              U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
              (abelianSheafToGrpSheafObjEquiv
                (((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀).over U)
                (op W) (Multiplicative.ofAdd 0))))) =
        (((abelianQuotientStack_picardStructure J
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)).choose_spec.choose_spec.choose_spec.1
          U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
          (abelianSheafToGrpSheafObjEquiv
            (((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀).over U)
            (op W) (Multiplicative.ofAdd 0)) := by
  let Q := sliceQuotientObjects J
    ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
    ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
    ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U
  letI : MonoidalCategory Q :=
    quotientPicardMonoidal J
      (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩
  let h := QuotientObject.pushforward (J := J.over U)
    (_root_.SheafOfModules.sliceSMul M₀ U s) (_root_.SheafOfModules.sliceSMul M₁ U s) comm
  letI hmon_h : h.Monoidal :=
    (QuotientObject.pushforward_local_additive
      (d := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)
      (d' := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U
      (_root_.SheafOfModules.sliceSMul M₀ U s) (_root_.SheafOfModules.sliceSMul M₀ U s)
      (_root_.SheafOfModules.sliceSMul M₁ U s) (_root_.SheafOfModules.sliceSMul M₁ U s)
      comm comm).1.choose.toMonoidal
  intro S _ mId χ hχ hεId W
  let unitSec :=
    (((abelianQuotientStack_picardStructure J
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)).choose_spec.choose_spec.choose_spec.1
      U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
      (abelianSheafToGrpSheafObjEquiv
        (((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀).over U)
        (op W) (Multiplicative.ofAdd 0))
  have hη : Functor.OplaxMonoidal.η S = χ.hom.app (𝟙_ Q) ≫ Functor.OplaxMonoidal.η h :=
    oplaxMonoidal_eta_eq_of_isMonoidal_comp_id mId hεId χ hχ
  rw [hη]
  change (Functor.OplaxMonoidal.η h).toIso.hom.hom.hom.app (op W)
    ((χ.hom.app (𝟙_ Q)).toIso.hom.hom.hom.app (op W)
      ((χ.inv.app (𝟙_ Q)).toIso.hom.hom.hom.app (op W)
        (((𝟙_ Q).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U s))).hom.app (op W) unitSec))) = unitSec
  have hinv : (χ.hom.app (𝟙_ Q)).toIso.hom.hom.hom.app (op W)
      ((χ.inv.app (𝟙_ Q)).toIso.hom.hom.hom.app (op W)
        (((𝟙_ Q).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U s))).hom.app (op W) unitSec)) =
      (((𝟙_ Q).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M₀ U s))).hom.app (op W) unitSec) := by
    change ((χ.inv.app (𝟙_ Q) ≫ χ.hom.app (𝟙_ Q)).toIso.hom.hom.hom.app (op W)) _ = _
    rw [χ.inv_hom_id_app (𝟙_ Q)]; rfl
  rw [hinv]
  exact quotientScalarCompat_eta_gen O hORing d U s comm W

/-- Simplifies the scalar-restriction compatibility equation when the comparison functors are
the identity functors on quotient fibres. -/
theorem quotientScalarCompat_res_hom
    {D E : Type u} [Category.{v} D] [Category.{v} E]
    {pb : D ⥤ E} {Su Hu : D ⥤ D} {Sv Hv : E ⥤ E}
    (χu : Su ⋙ 𝟭 D ≅ 𝟭 D ⋙ Hu) (χv : Sv ⋙ 𝟭 E ≅ 𝟭 E ⋙ Hv)
    (scalRes : Su ⋙ pb ≅ pb ⋙ Sv) (e : Hu ⋙ pb ≅ pb ⋙ Hv) (x : D)
    (heq : (𝟭 E).map (scalRes.hom.app x) ≫ (χv.hom.app (pb.obj x) ≫
        Hv.map ((Functor.rightUnitor pb ≪≫ (Functor.leftUnitor pb).symm).hom.app x)) =
      (Functor.rightUnitor pb ≪≫ (Functor.leftUnitor pb).symm).hom.app (Su.obj x) ≫
        pb.map (χu.hom.app x) ≫ e.hom.app ((𝟭 D).obj x)) :
    scalRes.hom.app x = pb.map (χu.hom.app x) ≫ e.hom.app x ≫ χv.inv.app (pb.obj x) := by
  have h1 : scalRes.hom.app x ≫ χv.hom.app (pb.obj x) = pb.map (χu.hom.app x) ≫ e.hom.app x := by
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app] at heq
    rw [Category.id_comp, Category.id_comp, Hv.map_id, Category.comp_id, Category.id_comp] at heq
    exact heq
  have h2 : χv.hom.app (pb.obj x) ≫ χv.inv.app (pb.obj x) = 𝟙 (Sv.obj (pb.obj x)) :=
    χv.hom_inv_id_app (pb.obj x)
  calc
    scalRes.hom.app x
      = scalRes.hom.app x ≫ 𝟙 (Sv.obj (pb.obj x)) := (Category.comp_id _).symm
    _ = (scalRes.hom.app x ≫ χv.hom.app (pb.obj x)) ≫ χv.inv.app (pb.obj x) := by
        rw [← h2, Category.assoc]
    _ = _ := by rw [h1, Category.assoc]

end ScalarCompatSections

set_option backward.isDefEq.respectTransparency false in
/-- An additive quotient pushforward along a morphism of arrows of sheaves of `O`-modules
commutes with the scalar-multiplication quotient pushforwards on every fibre, compatibly with
its section maps. -/
theorem additiveQuotientPushforward_scalarSquare
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (SheafOfModules.{w} (ringCatSheaf O))} (m : d ⟶ e)
    (g : (PicardStackDiagram.ofArrow J
        (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom))).Hom
      (PicardStackDiagram.ofArrow J
        (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom)))
      (quotientPicardRestriction J _) (quotientPicardRestriction J _))
    (hg : IsAdditiveQuotientPushforward J
      ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.map m :
        Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) ⟶
        Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom)) g)
    (U : C) (s : O.obj.obj (op U))
    (comm_d : (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) ≫
          _root_.SheafOfModules.sliceSMul d.right U s =
        _root_.SheafOfModules.sliceSMul d.left U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom))
    (comm_e : (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom) ≫
          _root_.SheafOfModules.sliceSMul e.right U s =
        _root_.SheafOfModules.sliceSMul e.left U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom)) :
    let h_d := QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul d.left U s)
      (_root_.SheafOfModules.sliceSMul d.right U s) comm_d
    let h_e := QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul e.left U s)
      (_root_.SheafOfModules.sliceSMul e.right U s) comm_e
    ∃ ρ : h_d ⋙ (g.toStrongTrans.app ⟨op U⟩).toFunctor ≅
        (g.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ h_e,
      ∀ (x : sliceQuotientObjects J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.left)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.right)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) U)
        (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
        (ρ.hom.app x).toIso.hom.hom.hom.app (op W)
            (hg.sectionMap (h_d.obj x) W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul d.left U s))).hom.app (op W) p)) =
          ((((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x).torsor.toMap
            ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul e.left U s))).hom.app (op W)
            (hg.sectionMap x W p)) := by
  let forget := SheafOfModules.toSheaf (ringCatSheaf O)
  let d' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map d.hom)
  let e' : Arrow (Sheaf J AddCommGrpCat.{w}) := Arrow.mk (forget.map e.hom)
  let sq : d' ⟶ e' := forget.mapArrow.map m
  let h_d := QuotientObject.pushforward (J := J.over U)
    (_root_.SheafOfModules.sliceSMul d.left U s)
    (_root_.SheafOfModules.sliceSMul d.right U s) comm_d
  let h_e := QuotientObject.pushforward (J := J.over U)
    (_root_.SheafOfModules.sliceSMul e.left U s)
    (_root_.SheafOfModules.sliceSMul e.right U s) comm_e
  have hG : (g.toStrongTrans.app ⟨op U⟩).toFunctor =
      sliceChainPushforward sq.left sq.right sq.w.symm U := hg.app_eq U
  have aux : ∀ (G : sliceQuotientObjects J d'.left d'.right d'.hom U ⥤
        sliceQuotientObjects J e'.left e'.right e'.hom U)
      (hG' : G = sliceChainPushforward sq.left sq.right sq.w.symm U),
      ∃ ρ : h_d ⋙ G ≅ G ⋙ h_e,
        ∀ (x : sliceQuotientObjects J d'.left d'.right d'.hom U)
          (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
          (ρ.hom.app x).toIso.hom.hom.hom.app (op W)
              (pushforwardSectionOf sq.left sq.right sq.w.symm hG' (h_d.obj x) W
                ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (_root_.SheafOfModules.sliceSMul d.left U s))).hom.app (op W) p)) =
            (((G.obj x).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul e.left U s))).hom.app (op W)
              (pushforwardSectionOf sq.left sq.right sq.w.symm hG' x W p)) := by
    intro G hG'
    subst hG'
    simp only [pushforwardSectionOf_rfl]
    exact QuotientObject.exists_pushforward_square (J := J.over U)
      (_root_.SheafOfModules.sliceSMul d.left U s)
      (_root_.SheafOfModules.sliceSMul d.right U s) comm_d
      ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
      ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
      (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w)
      ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
      ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
      (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w)
      (_root_.SheafOfModules.sliceSMul e.left U s)
      (_root_.SheafOfModules.sliceSMul e.right U s) comm_e
      (sliceSMul_comm m.left U s).symm (sliceSMul_comm m.right U s).symm
  exact aux (g.toStrongTrans.app ⟨op U⟩).toFunctor hG

set_option backward.isDefEq.respectTransparency false in
/-- The oplax unit of an additive quotient pushforward carries the pushed-forward chosen left
unit section of the source Picard unit to the chosen left unit section of the target Picard unit. -/
theorem additiveQuotientPushforward_eta_unit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d' e' : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d' ⟶ e')
    (g : (PicardStackDiagram.ofArrow J d').Hom (PicardStackDiagram.ofArrow J e')
      (quotientPicardRestriction J d') (quotientPicardRestriction J e'))
    (hg : IsAdditiveQuotientPushforward J sq g) (U : C) (W : Over U) :
    (@Functor.OplaxMonoidal.η _ _ (quotientPicardMonoidal J d' ⟨op U⟩) _ _
      (quotientPicardMonoidal J e' ⟨op U⟩) (g.toStrongTrans.app ⟨op U⟩).toFunctor
      (g.braided ⟨op U⟩).toMonoidal.toOplaxMonoidal).toIso.hom.hom.hom.app (op W)
      (hg.sectionMap (@MonoidalCategoryStruct.tensorUnit _ _
          (quotientPicardMonoidal J d' ⟨op U⟩).toMonoidalCategoryStruct) W
        ((((abelianQuotientStack_picardStructure J d'.left d'.right d'.hom).choose_spec.choose_spec.choose_spec.1 U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
          (abelianSheafToGrpSheafObjEquiv (d'.left.over U) (op W) (Multiplicative.ofAdd 0)))) =
      (((abelianQuotientStack_picardStructure J e'.left e'.right e'.hom).choose_spec.choose_spec.choose_spec.1 U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
        (abelianSheafToGrpSheafObjEquiv (e'.left.over U) (op W) (Multiplicative.ofAdd 0)) := by
  letI : MonoidalCategory (sliceQuotientObjects J d'.left d'.right d'.hom U) :=
    quotientPicardMonoidal J d' ⟨op U⟩
  letI : MonoidalCategory (sliceQuotientObjects J e'.left e'.right e'.hom U) :=
    quotientPicardMonoidal J e' ⟨op U⟩
  let G : sliceQuotientObjects J d'.left d'.right d'.hom U ⥤
      sliceQuotientObjects J e'.left e'.right e'.hom U := (g.toStrongTrans.app ⟨op U⟩).toFunctor
  letI : G.Monoidal := (g.braided ⟨op U⟩).toMonoidal
  let unitSpec_d :=
    ((abelianQuotientStack_picardStructure J d'.left d'.right d'.hom).choose_spec.choose_spec.choose_spec.1 U).2.2.2.1
  let unitSpec_e :=
    ((abelianQuotientStack_picardStructure J e'.left e'.right e'.hom).choose_spec.choose_spec.choose_spec.1 U).2.2.2.1
  refine @sliceQuotient_monoidal_eta_section C _ J _ _ d'.left d'.right e'.left e'.right d'.hom e'.hom U G
    (g.braided ⟨op U⟩).toMonoidal
    (fun x W p => hg.sectionMap x W p)
    (fun f W p => hg.sectionMap_map f W p)
    (fun x y W p q => hg.sectionMap_ten U x y W p q)
    W _ ?_ _ ?_
  · intro y q; rw [quotientPicardSection_eq_choose]; exact (unitSpec_d.choose_spec y W q).1
  · intro y q; rw [quotientPicardSection_eq_choose]; exact (unitSpec_e.choose_spec y W q).1

set_option backward.isDefEq.respectTransparency false in
/-- Builds an opaque scalar-compatibility isomorphism on a fibre `(U, s)` for an additive quotient
pushforward `g`, together with its local-section action on transferred generators. -/
theorem exists_scalarIso_of_additivePushforward
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (SheafOfModules.{w} (ringCatSheaf O))} (m : d ⟶ e)
    (g : (PicardStackDiagram.ofArrow J
        (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom))).Hom
      (PicardStackDiagram.ofArrow J
        (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom)))
      (quotientPicardRestriction J _) (quotientPicardRestriction J _))
    (hg : IsAdditiveQuotientPushforward J
      ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.map m :
        Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) ⟶
        Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom)) g)
    (U : C) (s : O.obj.obj (op U))
    (comm_d : (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) ≫
          _root_.SheafOfModules.sliceSMul d.right U s =
        _root_.SheafOfModules.sliceSMul d.left U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom))
    (comm_e : (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom) ≫
          _root_.SheafOfModules.sliceSMul e.right U s =
        _root_.SheafOfModules.sliceSMul e.left U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom))
    (scal_d : sliceQuotientObjects J
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.left)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.right)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) U ⥤
      sliceQuotientObjects J
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.left)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.right)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) U)
    (scal_e : sliceQuotientObjects J
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.left)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.right)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom) U ⥤
      sliceQuotientObjects J
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.left)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.right)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom) U)
    (χ_d : scal_d ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul d.left U s)
      (_root_.SheafOfModules.sliceSMul d.right U s) comm_d)
    (χ_e : scal_e ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul e.left U s)
      (_root_.SheafOfModules.sliceSMul e.right U s) comm_e) :
    ∃ sc : scal_d ⋙ (g.toStrongTrans.app ⟨op U⟩).toFunctor ≅
        (g.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ scal_e,
      ∀ (x : sliceQuotientObjects J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.left)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.right)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom) U)
        (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
        (sc.hom.app x).toIso.hom.hom.hom.app (op W)
            (hg.sectionMap (scal_d.obj x) W
              ((χ_d.inv.app x).toIso.hom.hom.hom.app (op W)
                ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (_root_.SheafOfModules.sliceSMul d.left U s))).hom.app (op W) p))) =
          (χ_e.inv.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x)).toIso.hom.hom.hom.app (op W)
            ((((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x).torsor.toMap
              ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul e.left U s))).hom.app (op W)
              (hg.sectionMap x W p)) := by
  obtain ⟨ρ, hρ⟩ := additiveQuotientPushforward_scalarSquare O m g hg U s comm_d comm_e
  let α_d := (Functor.rightUnitor scal_d).symm ≪≫ χ_d ≪≫ Functor.leftUnitor _
  let α_e := (Functor.rightUnitor scal_e).symm ≪≫ χ_e ≪≫ Functor.leftUnitor _
  have hα_d_hom : ∀ x, α_d.hom.app x = χ_d.hom.app x := fun x => by simp [α_d]
  have hα_e_inv : ∀ x, α_e.inv.app x = χ_e.inv.app x := by
    intro x
    dsimp only [α_e, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
      Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app, Functor.comp_obj, Functor.id_obj]
    rw [Category.id_comp, Category.comp_id]
  refine ⟨Functor.isoWhiskerRight α_d (g.toStrongTrans.app ⟨op U⟩).toFunctor ≪≫ ρ ≪≫
    Functor.isoWhiskerLeft (g.toStrongTrans.app ⟨op U⟩).toFunctor α_e.symm, fun x W p => ?_⟩
  change (α_e.inv.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x)).toIso.hom.hom.hom.app (op W)
      ((ρ.hom.app x).toIso.hom.hom.hom.app (op W)
        (((g.toStrongTrans.app ⟨op U⟩).toFunctor.map (α_d.hom.app x)).toIso.hom.hom.hom.app (op W)
          (hg.sectionMap (scal_d.obj x) W
            ((χ_d.inv.app x).toIso.hom.hom.hom.app (op W)
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul d.left U s))).hom.app (op W) p))))) = _
  rw [hα_e_inv, hα_d_hom]
  have hsm := hg.sectionMap_map (χ_d.hom.app x) W
    ((χ_d.inv.app x).toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul d.left U s))).hom.app (op W) p))
  have hinv : (χ_d.hom.app x).toIso.hom.hom.hom.app (op W)
      ((χ_d.inv.app x).toIso.hom.hom.hom.app (op W)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul d.left U s))).hom.app (op W) p)) =
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul d.left U s))).hom.app (op W) p := by
    change ((χ_d.inv.app x ≫ χ_d.hom.app x).toIso.hom.hom.hom.app (op W)) _ = _
    rw [χ_d.inv_hom_id_app x]; rfl
  exact congrArg ((χ_e.inv.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x)).toIso.hom.hom.hom.app (op W))
    ((congrArg ((ρ.hom.app x).toIso.hom.hom.hom.app (op W))
      (hsm.trans (congrArg (hg.sectionMap _ W) hinv))).trans
      (hρ x W p))

/-- Purely polymorphic transport of a `PicardStackMorphism` and `PicardStackScalarCompatibility`
from canonical monoidal/symmetric/restriction structures `(monP, symP, resP)` and
`(monQ, symQ, resQ)` to `(LP.monoidal, LP.symmetric, LP.restrictionMonoidal)` and
`(LQ.monoidal, LQ.symmetric, LQ.restrictionMonoidal)`. -/
theorem mk_picardStackMorphism_of_eq
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (monP : ∀ c : LocallyDiscrete Cᵒᵖ, MonoidalCategory (P.obj c))
    (symP : ∀ c : LocallyDiscrete Cᵒᵖ, letI := monP c; SymmetricCategory (P.obj c))
    (resP : ∀ {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V),
      letI := monP U; letI := monP V; (P.map f).toFunctor.Monoidal)
    (monQ : ∀ c : LocallyDiscrete Cᵒᵖ, MonoidalCategory (Q.obj c))
    (symQ : ∀ c : LocallyDiscrete Cᵒᵖ, letI := monQ c; SymmetricCategory (Q.obj c))
    (resQ : ∀ {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V),
      letI := monQ U; letI := monQ V; (Q.map f).toFunctor.Monoidal)
    (hMonP : ∀ U : C, LP.monoidal U = monP ⟨op U⟩)
    (hSymP : ∀ U : C, HEq (LP.symmetric U) (symP ⟨op U⟩))
    (hResP : ∀ ⦃U V : LocallyDiscrete Cᵒᵖ⦄ (f : U ⟶ V), HEq (LP.restrictionMonoidal f) (resP f))
    (hMonQ : ∀ U : C, LQ.monoidal U = monQ ⟨op U⟩)
    (hSymQ : ∀ U : C, HEq (LQ.symmetric U) (symQ ⟨op U⟩))
    (hResQ : ∀ ⦃U V : LocallyDiscrete Cᵒᵖ⦄ (f : U ⟶ V), HEq (LQ.restrictionMonoidal f) (resQ f))
    (g : PicardStackMorphism P Q monP monQ symP symQ resP resQ)
    (scIso : ∀ (U : C) (s : O.obj.obj (op U)),
      LP.scalar U s ⋙ (g.toStrongTrans.app ⟨op U⟩).toFunctor ≅
        (g.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ LQ.scalar U s)
    (hres : ∀ {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U)) (x : P.obj ⟨op U⟩),
      (g.toStrongTrans.app ⟨op V⟩).toFunctor.map ((LP.scalarRestriction f s).hom.app x) ≫
          (scIso V (O.obj.map f.op s)).hom.app ((P.map f.op.toLoc).toFunctor.obj x) ≫
          (LQ.scalar V (O.obj.map f.op s)).map
            ((g.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app x) =
        (g.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LP.scalar U s).obj x) ≫
          (Q.map f.op.toLoc).toFunctor.map ((scIso U s).hom.app x) ≫
          (LQ.scalarRestriction f s).hom.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x))
    (hone : ∀ (U : C) (x : P.obj ⟨op U⟩),
      (scIso U 1).hom.app x ≫
          (LQ.scalarOne U).hom.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
        (g.toStrongTrans.app ⟨op U⟩).toFunctor.map ((LP.scalarOne U).hom.app x))
    (hmul : ∀ (U : C) (s t : O.obj.obj (op U)) (x : P.obj ⟨op U⟩),
      (scIso U (s * t)).hom.app x ≫
          (LQ.scalarMul U s t).hom.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
        (g.toStrongTrans.app ⟨op U⟩).toFunctor.map ((LP.scalarMul U s t).hom.app x) ≫
          (scIso U s).hom.app ((LP.scalar U t).obj x) ≫
          (LQ.scalar U s).map ((scIso U t).hom.app x))
    (hzero : ∀ (U : C) (x : P.obj ⟨op U⟩)
        (monG : @Functor.Monoidal _ _ (LP.monoidal U) _ _ (LQ.monoidal U)
          (g.toStrongTrans.app ⟨op U⟩).toFunctor),
      HEq monG (g.braided ⟨op U⟩).toMonoidal →
      (scIso U 0).hom.app x ≫
          (LQ.scalarZero U).hom.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
        (g.toStrongTrans.app ⟨op U⟩).toFunctor.map ((LP.scalarZero U).hom.app x) ≫
          @Functor.OplaxMonoidal.η _ _ (LP.monoidal U) _ _ (LQ.monoidal U)
            (g.toStrongTrans.app ⟨op U⟩).toFunctor monG.toOplaxMonoidal)
    (hunit : ∀ (U : C) (s : O.obj.obj (op U))
        (monG : @Functor.Monoidal _ _ (LP.monoidal U) _ _ (LQ.monoidal U)
          (g.toStrongTrans.app ⟨op U⟩).toFunctor),
      HEq monG (g.braided ⟨op U⟩).toMonoidal →
      (scIso U s).hom.app (@MonoidalCategoryStruct.tensorUnit _ _
          (LP.monoidal U).toMonoidalCategoryStruct) ≫
          (LQ.scalar U s).map (@Functor.OplaxMonoidal.η _ _ (LP.monoidal U) _ _ (LQ.monoidal U)
            (g.toStrongTrans.app ⟨op U⟩).toFunctor monG.toOplaxMonoidal) ≫
          @Functor.OplaxMonoidal.η _ _ (LQ.monoidal U) _ _ (LQ.monoidal U)
            (LQ.scalar U s) (LQ.scalarMonoidal U s).toOplaxMonoidal =
        (g.toStrongTrans.app ⟨op U⟩).toFunctor.map
            (@Functor.OplaxMonoidal.η _ _ (LP.monoidal U) _ _ (LP.monoidal U)
              (LP.scalar U s) (LP.scalarMonoidal U s).toOplaxMonoidal) ≫
          @Functor.OplaxMonoidal.η _ _ (LP.monoidal U) _ _ (LQ.monoidal U)
            (g.toStrongTrans.app ⟨op U⟩).toFunctor monG.toOplaxMonoidal) :
    ∃ F : PicardStackMorphism P Q
        (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f),
      Nonempty (PicardStackScalarCompatibility LP LQ F) ∧ F.toStrongTrans = g.toStrongTrans := by
  cases LP with
  | @mk grp_d stk_d mon_d sym_d inv_d res_d resId_d resComp_d scal_d scalMon_d scalBr_d
      scalMul_d scalAdd_d scalOne_d scalZero_d scalMulM_d scalOneM_d scalAddU_d scalAddT_d
      scalZeroU_d scalZeroT_d mulAssoc_d oneMul_d mulOne_d addAssoc_d zeroAdd_d addZero_d
      addComm_d mulAdd_d addMul_d mulZero_d zeroMul_d scalRes_d scalResM_d resMul_d resAdd_d
      resOne_d resZero_d resIdS_d resCompS_d =>
  obtain rfl : mon_d = fun U => monP ⟨op U⟩ := funext hMonP
  obtain rfl : sym_d = fun U => symP ⟨op U⟩ := funext fun U => eq_of_heq (hSymP U)
  have hres_d_eq : @res_d = @resP := by
    change (fun U V f => @res_d U V f) = fun U V f => @resP U V f
    exact funext fun U => funext fun V => funext fun f => eq_of_heq (hResP f)
  subst hres_d_eq
  cases LQ with
  | @mk grp_e stk_e mon_e sym_e inv_e res_e resId_e resComp_e scal_e scalMon_e scalBr_e
      scalMul_e scalAdd_e scalOne_e scalZero_e scalMulM_e scalOneM_e scalAddU_e scalAddT_e
      scalZeroU_e scalZeroT_e mulAssoc_e oneMul_e mulOne_e addAssoc_e zeroAdd_e addZero_e
      addComm_e mulAdd_e addMul_e mulZero_e zeroMul_e scalRes_e scalResM_e resMul_e resAdd_e
      resOne_e resZero_e resIdS_e resCompS_e =>
  obtain rfl : mon_e = fun U => monQ ⟨op U⟩ := funext hMonQ
  obtain rfl : sym_e = fun U => symQ ⟨op U⟩ := funext fun U => eq_of_heq (hSymQ U)
  have hres_e_eq : @res_e = @resQ := by
    change (fun U V f => @res_e U V f) = fun U V f => @resQ U V f
    exact funext fun U => funext fun V => funext fun f => eq_of_heq (hResQ f)
  subst hres_e_eq
  exact ⟨g, ⟨{
    scalarIso := scIso
    restriction := hres
    one := hone
    zero := fun U x => hzero U x (g.braided ⟨op U⟩).toMonoidal HEq.rfl
    mul := hmul
    scalarOnUnit := fun U s => hunit U s (g.braided ⟨op U⟩).toMonoidal HEq.rfl
  }⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Transport an additive quotient pushforward witness across an equality of underlying arrows
without unfolding `quotientPicardMonoidal` or `abelianQuotientStack_picardStructure`. -/
theorem transport_additivePushforward_arrow
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d₁ d₂ e₁ e₂ : Arrow (Sheaf J AddCommGrpCat.{w})}
    (hd : d₁ = d₂) (he : e₁ = e₂)
    (sq₁ : d₁ ⟶ e₁) (sq₂ : d₂ ⟶ e₂) (hsq : HEq sq₁ sq₂)
    (g : (PicardStackDiagram.ofArrow J d₁).Hom (PicardStackDiagram.ofArrow J e₁)
      (quotientPicardRestriction J d₁) (quotientPicardRestriction J e₁))
    (hg : IsAdditiveQuotientPushforward J sq₁ g)
    (T : Pseudofunctor.StrongTrans (abelianQuotientStack J d₂.left d₂.right d₂.hom)
      (abelianQuotientStack J e₂.left e₂.right e₂.hom))
    (hT : HEq T g.toStrongTrans) :
    ∃ g' : (PicardStackDiagram.ofArrow J d₂).Hom (PicardStackDiagram.ofArrow J e₂)
        (quotientPicardRestriction J d₂) (quotientPicardRestriction J e₂),
      IsAdditiveQuotientPushforward J sq₂ g' ∧ T = g'.toStrongTrans := by
  subst hd; subst he
  obtain rfl := eq_of_heq hsq
  exact ⟨g, hg, eq_of_heq hT⟩

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise zero-scalar section formula for a single arrow `d` whose fibre monoidal structure
`monD` equals `quotientPicardMonoidal J d' ⟨op U⟩`, eliminating both `hd'` and `hMD` locally. -/
theorem quotientScalarCompat_zero_of_monEq
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    (hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {M₀ M₁ : SheafOfModules.{w} (⟨_, hORing⟩ : Sheaf J RingCat.{w})} (d : M₀ ⟶ M₁)
    (U : C)
    (monD : MonoidalCategory (sliceQuotientObjects J
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U))
    (hMD : monD = quotientPicardMonoidal J
      (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩)
    (comm : ∀ s : O.obj.obj (op U),
      (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) ≫
          _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d))
    (scal : O.obj.obj (op U) →
      sliceQuotientObjects J
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U ⥤
      sliceQuotientObjects J
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (χ : ∀ s, scal s ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M₀ U s)
      (_root_.SheafOfModules.sliceSMul M₁ U s) (comm s))
    (scalZero : letI := monD; scal 0 ≅ 𝟙_ _)
    (h0 : @QuotientScalarOperationComparison.zero C _ J O hORing
        M₀ M₁ d _ _ _ _ U comm (𝟭 _)
        scal χ monD
        (cast (congrArg (fun m' => @Functor.Monoidal _ _ m' _ _
            (quotientPicardMonoidal J
              (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩)
            (𝟭 _)) hMD.symm)
          (letI := quotientPicardMonoidal J
            (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩
           (inferInstance : (𝟭 _).Monoidal)))
        scalZero)
    (x : sliceQuotientObjects J
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
        ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((scalZero.hom.app x).toIso.hom.hom.hom.app (op W))
      (((χ 0).inv.app x).toIso.hom.hom.hom.app (op W)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U 0))).hom.app (op W) p)) =
      Eq.mp (congrArg (fun m' =>
          (@MonoidalCategoryStruct.tensorUnit _ _ m'.toMonoidalCategoryStruct).torsor.sheaf.obj.obj (op W))
        hMD.symm)
        ((((abelianQuotientStack_picardStructure J
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)).choose_spec.choose_spec.choose_spec.1
          U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
          (abelianSheafToGrpSheafObjEquiv
            (((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀).over U)
            (op W) (Multiplicative.ofAdd 0))) := by
  subst hMD
  exact quotientScalarCompat_zero_gen O hORing d U comm scal χ scalZero h0 rfl x W p

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise zero scalar-compatibility cell on a single fibre `U` for abstract abelian arrows
`d' e'`, transporting `monD` and `monE` locally to `quotientPicardMonoidal` so `cast` collapses
to `rfl` without unfolding `SheafOfModules.toSheaf`. -/
theorem quotientScalarCompat_zero_cell
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d' e' : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d' ⟶ e')
    (g : (PicardStackDiagram.ofArrow J d').Hom (PicardStackDiagram.ofArrow J e')
      (quotientPicardRestriction J d') (quotientPicardRestriction J e'))
    (hg : IsAdditiveQuotientPushforward J sq g) (U : C)
    (monD : MonoidalCategory (sliceQuotientObjects J d'.left d'.right d'.hom U))
    (monE : MonoidalCategory (sliceQuotientObjects J e'.left e'.right e'.hom U))
    (hMD : monD = quotientPicardMonoidal J d' ⟨op U⟩)
    (hME : monE = quotientPicardMonoidal J e' ⟨op U⟩)
    (monG : @Functor.Monoidal _ _ monD _ _ monE (g.toStrongTrans.app ⟨op U⟩).toFunctor)
    (hmonG : HEq monG (g.braided ⟨op U⟩).toMonoidal)
    (S0_d H0_d : sliceQuotientObjects J d'.left d'.right d'.hom U ⥤
      sliceQuotientObjects J d'.left d'.right d'.hom U)
    (S0_e H0_e : sliceQuotientObjects J e'.left e'.right e'.hom U ⥤
      sliceQuotientObjects J e'.left e'.right e'.hom U)
    (χ0_d : S0_d ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ H0_d)
    (χ0_e : S0_e ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ H0_e)
    (sc0 : S0_d ⋙ (g.toStrongTrans.app ⟨op U⟩).toFunctor ≅
      (g.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ S0_e)
    (scalZero_d : letI := monD; S0_d ≅ 𝟙_ _)
    (scalZero_e : letI := monE; S0_e ≅ 𝟙_ _)
    (gen_d : ∀ (y : sliceQuotientObjects J d'.left d'.right d'.hom U) (W : Over U),
      y.torsor.sheaf.obj.obj (op W) → (H0_d.obj y).torsor.sheaf.obj.obj (op W))
    (gen_e : ∀ (y : sliceQuotientObjects J e'.left e'.right e'.hom U) (W : Over U),
      y.torsor.sheaf.obj.obj (op W) → (H0_e.obj y).torsor.sheaf.obj.obj (op W))
    (x : sliceQuotientObjects J d'.left d'.right d'.hom U)
    (hsc0 : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (sc0.hom.app x).toIso.hom.hom.hom.app (op W)
        (hg.sectionMap (S0_d.obj x) W
          ((χ0_d.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d x W p))) =
        (χ0_e.inv.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x)).toIso.hom.hom.hom.app (op W)
          (gen_e ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) W (hg.sectionMap x W p)))
    (h0_d : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      ((scalZero_d.hom.app x).toIso.hom.hom.hom.app (op W))
        ((χ0_d.inv.app x).toIso.hom.hom.hom.app (op W) (gen_d x W p)) =
        Eq.mp (congrArg (fun m' =>
            (@MonoidalCategoryStruct.tensorUnit _ _ m'.toMonoidalCategoryStruct).torsor.sheaf.obj.obj (op W))
          hMD.symm)
          ((((abelianQuotientStack_picardStructure J d'.left d'.right d'.hom).choose_spec.choose_spec.choose_spec.1
            U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
            (abelianSheafToGrpSheafObjEquiv (d'.left.over U) (op W) (Multiplicative.ofAdd 0))))
    (h0_e : ∀ (W : Over U)
        (p : ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x).torsor.sheaf.obj.obj (op W)),
      ((scalZero_e.hom.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x)).toIso.hom.hom.hom.app (op W))
        ((χ0_e.inv.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x)).toIso.hom.hom.hom.app (op W)
          (gen_e ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) W p)) =
        Eq.mp (congrArg (fun m' =>
            (@MonoidalCategoryStruct.tensorUnit _ _ m'.toMonoidalCategoryStruct).torsor.sheaf.obj.obj (op W))
          hME.symm)
          ((((abelianQuotientStack_picardStructure J e'.left e'.right e'.hom).choose_spec.choose_spec.choose_spec.1
            U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
            (abelianSheafToGrpSheafObjEquiv (e'.left.over U) (op W) (Multiplicative.ofAdd 0)))) :
    (sc0.hom.app x) ≫ (scalZero_e.hom.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x)) =
      (g.toStrongTrans.app ⟨op U⟩).toFunctor.map (scalZero_d.hom.app x) ≫
        @Functor.OplaxMonoidal.η _ _ monD _ _ monE
          (g.toStrongTrans.app ⟨op U⟩).toFunctor monG.toOplaxMonoidal := by
  subst hMD; subst hME
  obtain rfl := eq_of_heq hmonG
  exact @sliceQuotient_scalarCompat_zero C _ J _ _ d'.left d'.right e'.left e'.right d'.hom e'.hom U
    (quotientPicardMonoidal J d' ⟨op U⟩) (quotientPicardMonoidal J e' ⟨op U⟩)
    (g.toStrongTrans.app ⟨op U⟩).toFunctor (g.braided ⟨op U⟩).toMonoidal
    (fun y W p => hg.sectionMap y W p) (fun u W p => hg.sectionMap_map u W p)
    S0_d S0_e H0_d H0_e χ0_d χ0_e sc0 scalZero_d scalZero_e gen_d gen_e
    (fun W => (((abelianQuotientStack_picardStructure J d'.left d'.right d'.hom).choose_spec.choose_spec.choose_spec.1
        U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
      (abelianSheafToGrpSheafObjEquiv (d'.left.over U) (op W) (Multiplicative.ofAdd 0)))
    (fun W => (((abelianQuotientStack_picardStructure J e'.left e'.right e'.hom).choose_spec.choose_spec.choose_spec.1
        U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
      (abelianSheafToGrpSheafObjEquiv (e'.left.over U) (op W) (Multiplicative.ofAdd 0)))
    x hsc0 h0_d h0_e (fun W => additiveQuotientPushforward_eta_unit sq g hg U W)

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise oplax-unit section formula for a single arrow `d` whose fibre monoidal structure
`monD` equals `quotientPicardMonoidal J d' ⟨op U⟩`, eliminating both `hd'` and `hMD` locally. -/
theorem quotientScalarCompat_eta_of_monEq
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    (hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {M₀ M₁ : SheafOfModules.{w} (⟨_, hORing⟩ : Sheaf J RingCat.{w})} (d : M₀ ⟶ M₁)
    (U : C) (s : O.obj.obj (op U))
    (monD : MonoidalCategory (sliceQuotientObjects J
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U))
    (hMD : monD = quotientPicardMonoidal J
      (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩)
    (comm : (J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) ≫
          _root_.SheafOfModules.sliceSMul M₁ U s =
        _root_.SheafOfModules.sliceSMul M₀ U s ≫
          (J.overPullback AddCommGrpCat U).map
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d))
    (scal : sliceQuotientObjects J
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U ⥤
      sliceQuotientObjects J
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
      ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U)
    (scalMon : letI := monD; scal.Monoidal)
    (χ : scal ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M₀ U s)
      (_root_.SheafOfModules.sliceSMul M₁ U s) comm)
    (hχ :
      let mD := cast (congrArg (fun m' => @Functor.Monoidal _ _ m' _ _
          (quotientPicardMonoidal J
            (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩)
          (𝟭 _)) hMD.symm)
        (letI := quotientPicardMonoidal J
          (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩
         (inferInstance : (𝟭 _).Monoidal))
      let hmon_h := (QuotientObject.pushforward_local_additive
        (d := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)
        (d' := (SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d) U
        (_root_.SheafOfModules.sliceSMul M₀ U s) (_root_.SheafOfModules.sliceSMul M₀ U s)
        (_root_.SheafOfModules.sliceSMul M₁ U s) (_root_.SheafOfModules.sliceSMul M₁ U s)
        comm comm).1.choose.toMonoidal
      @NatTrans.IsMonoidal _ _ monD _ _
        (quotientPicardMonoidal J
          (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩)
        (scal ⋙ 𝟭 _) (𝟭 _ ⋙ QuotientObject.pushforward (J := J.over U)
          (_root_.SheafOfModules.sliceSMul M₀ U s)
          (_root_.SheafOfModules.sliceSMul M₁ U s) comm)
        χ.hom
        (@Functor.LaxMonoidal.comp _ _ monD _ _ monD _ _
          (quotientPicardMonoidal J
            (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩)
          scal (𝟭 _) scalMon.toLaxMonoidal mD.toLaxMonoidal)
        (@Functor.LaxMonoidal.comp _ _ monD _ _
          (quotientPicardMonoidal J
            (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩)
          _ _
          (quotientPicardMonoidal J
            (Arrow.mk ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)) ⟨op U⟩)
          (𝟭 _) _ mD.toLaxMonoidal hmon_h.toLaxMonoidal))
    (W : Over U) :
    let uSec : (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct).torsor.sheaf.obj.obj (op W) :=
      Eq.mp (congrArg (fun m' =>
          (@MonoidalCategoryStruct.tensorUnit _ _ m'.toMonoidalCategoryStruct).torsor.sheaf.obj.obj (op W))
        hMD.symm)
        ((((abelianQuotientStack_picardStructure J
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀)
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₁)
            ((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).map d)).choose_spec.choose_spec.choose_spec.1
          U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
          (abelianSheafToGrpSheafObjEquiv
            (((SheafOfModules.toSheaf (⟨_, hORing⟩ : Sheaf J RingCat.{w})).obj M₀).over U)
            (op W) (Multiplicative.ofAdd 0)))
    (@Functor.OplaxMonoidal.η _ _ monD _ _ monD scal scalMon.toOplaxMonoidal).toIso.hom.hom.hom.app (op W)
      ((χ.inv.app (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct)).toIso.hom.hom.hom.app (op W)
        (((@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct).torsor.toMap
              ((abelianSheafToGrpSheaf (J.over U)).map
                (_root_.SheafOfModules.sliceSMul M₀ U s))).hom.app (op W)
          uSec)) =
      uSec := by
  subst hMD
  exact @quotientScalarCompat_eta_section C _ J O hORing _ _ M₀ M₁ d U s
    comm scal scalMon _ χ hχ rfl W

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise unit scalar-compatibility cell on a single fibre `U` for abstract abelian arrows
`d' e'`, transporting `monD` and `monE` locally to `quotientPicardMonoidal` without unfolding
`SheafOfModules.toSheaf`. -/
theorem quotientScalarCompat_unit_cell
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d' e' : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d' ⟶ e')
    (g : (PicardStackDiagram.ofArrow J d').Hom (PicardStackDiagram.ofArrow J e')
      (quotientPicardRestriction J d') (quotientPicardRestriction J e'))
    (hg : IsAdditiveQuotientPushforward J sq g) (U : C)
    (monD : MonoidalCategory (sliceQuotientObjects J d'.left d'.right d'.hom U))
    (monE : MonoidalCategory (sliceQuotientObjects J e'.left e'.right e'.hom U))
    (hMD : monD = quotientPicardMonoidal J d' ⟨op U⟩)
    (hME : monE = quotientPicardMonoidal J e' ⟨op U⟩)
    (monG : @Functor.Monoidal _ _ monD _ _ monE (g.toStrongTrans.app ⟨op U⟩).toFunctor)
    (hmonG : HEq monG (g.braided ⟨op U⟩).toMonoidal)
    (scal_d : sliceQuotientObjects J d'.left d'.right d'.hom U ⥤
      sliceQuotientObjects J d'.left d'.right d'.hom U)
    (scal_e : sliceQuotientObjects J e'.left e'.right e'.hom U ⥤
      sliceQuotientObjects J e'.left e'.right e'.hom U)
    (scalMon_d : letI := monD; scal_d.Monoidal)
    (scalMon_e : letI := monE; scal_e.Monoidal)
    (H_e : sliceQuotientObjects J e'.left e'.right e'.hom U ⥤
      sliceQuotientObjects J e'.left e'.right e'.hom U)
    (χ_e : scal_e ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ H_e)
    (sc : scal_d ⋙ (g.toStrongTrans.app ⟨op U⟩).toFunctor ≅
      (g.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ scal_e)
    (gen_e : ∀ (y : sliceQuotientObjects J e'.left e'.right e'.hom U) (W : Over U),
      y.torsor.sheaf.obj.obj (op W) → (H_e.obj y).torsor.sheaf.obj.obj (op W))
    (sec_d : ∀ W : Over U,
      (scal_d.obj (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct)).torsor.sheaf.obj.obj (op W))
    (hgen_e_map : ∀ {x y : sliceQuotientObjects J e'.left e'.right e'.hom U} (f : x ⟶ y)
      (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (H_e.map f).toIso.hom.hom.hom.app (op W) (gen_e x W p) =
        gen_e y W (f.toIso.hom.hom.hom.app (op W) p))
    (hη_d : ∀ W : Over U,
      let uSec : (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct).torsor.sheaf.obj.obj (op W) :=
        Eq.mp (congrArg (fun m' =>
            (@MonoidalCategoryStruct.tensorUnit _ _ m'.toMonoidalCategoryStruct).torsor.sheaf.obj.obj (op W))
          hMD.symm)
          ((((abelianQuotientStack_picardStructure J d'.left d'.right d'.hom).choose_spec.choose_spec.choose_spec.1
            U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
            (abelianSheafToGrpSheafObjEquiv (d'.left.over U) (op W) (Multiplicative.ofAdd 0)))
      (@Functor.OplaxMonoidal.η _ _ monD _ _ monD scal_d scalMon_d.toOplaxMonoidal).toIso.hom.hom.hom.app (op W)
        (sec_d W) = uSec)
    (hη_e : ∀ W : Over U,
      let uSec : (@MonoidalCategoryStruct.tensorUnit _ _ monE.toMonoidalCategoryStruct).torsor.sheaf.obj.obj (op W) :=
        Eq.mp (congrArg (fun m' =>
            (@MonoidalCategoryStruct.tensorUnit _ _ m'.toMonoidalCategoryStruct).torsor.sheaf.obj.obj (op W))
          hME.symm)
          ((((abelianQuotientStack_picardStructure J e'.left e'.right e'.hom).choose_spec.choose_spec.choose_spec.1
            U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
            (abelianSheafToGrpSheafObjEquiv (e'.left.over U) (op W) (Multiplicative.ofAdd 0)))
      (@Functor.OplaxMonoidal.η _ _ monE _ _ monE scal_e scalMon_e.toOplaxMonoidal).toIso.hom.hom.hom.app (op W)
        ((χ_e.inv.app (@MonoidalCategoryStruct.tensorUnit _ _ monE.toMonoidalCategoryStruct)).toIso.hom.hom.hom.app (op W)
          (gen_e (@MonoidalCategoryStruct.tensorUnit _ _ monE.toMonoidalCategoryStruct) W uSec)) = uSec)
    (hsc_unit : ∀ W : Over U,
      let uSec : (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct).torsor.sheaf.obj.obj (op W) :=
        Eq.mp (congrArg (fun m' =>
            (@MonoidalCategoryStruct.tensorUnit _ _ m'.toMonoidalCategoryStruct).torsor.sheaf.obj.obj (op W))
          hMD.symm)
          ((((abelianQuotientStack_picardStructure J d'.left d'.right d'.hom).choose_spec.choose_spec.choose_spec.1
            U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
            (abelianSheafToGrpSheafObjEquiv (d'.left.over U) (op W) (Multiplicative.ofAdd 0)))
      (sc.hom.app (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct)).toIso.hom.hom.hom.app (op W)
        (hg.sectionMap (scal_d.obj (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct)) W (sec_d W)) =
        (χ_e.inv.app ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj
          (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct))).toIso.hom.hom.hom.app (op W)
          (gen_e ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj
            (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct)) W
            (hg.sectionMap (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct) W uSec))) :
    (sc.hom.app (@MonoidalCategoryStruct.tensorUnit _ _ monD.toMonoidalCategoryStruct)) ≫
        scal_e.map (@Functor.OplaxMonoidal.η _ _ monD _ _ monE
          (g.toStrongTrans.app ⟨op U⟩).toFunctor monG.toOplaxMonoidal) ≫
        @Functor.OplaxMonoidal.η _ _ monE _ _ monE scal_e scalMon_e.toOplaxMonoidal =
      (g.toStrongTrans.app ⟨op U⟩).toFunctor.map
          (@Functor.OplaxMonoidal.η _ _ monD _ _ monD scal_d scalMon_d.toOplaxMonoidal) ≫
        @Functor.OplaxMonoidal.η _ _ monD _ _ monE
          (g.toStrongTrans.app ⟨op U⟩).toFunctor monG.toOplaxMonoidal := by
  subst hMD; subst hME
  obtain rfl := eq_of_heq hmonG
  exact @sliceQuotient_scalarOnUnit_of_sections C _ J _ _ d'.left d'.right e'.left e'.right d'.hom e'.hom U
    (quotientPicardMonoidal J d' ⟨op U⟩) (quotientPicardMonoidal J e' ⟨op U⟩)
    (g.toStrongTrans.app ⟨op U⟩).toFunctor (g.braided ⟨op U⟩).toMonoidal
    scal_d scalMon_d scal_e scalMon_e H_e χ_e sc
    (fun y W p => hg.sectionMap y W p) gen_e
    (fun W => (((abelianQuotientStack_picardStructure J d'.left d'.right d'.hom).choose_spec.choose_spec.choose_spec.1
        U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
      (abelianSheafToGrpSheafObjEquiv (d'.left.over U) (op W) (Multiplicative.ofAdd 0)))
    (fun W => (((abelianQuotientStack_picardStructure J e'.left e'.right e'.hom).choose_spec.choose_spec.choose_spec.1
        U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
      (abelianSheafToGrpSheafObjEquiv (e'.left.over U) (op W) (Multiplicative.ofAdd 0)))
    sec_d (fun f W p => hg.sectionMap_map f W p) hgen_e_map
    (fun W => additiveQuotientPushforward_eta_unit sq g hg U W)
    hη_d hη_e hsc_unit

end HodgeAtoms.Stack
