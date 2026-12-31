module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

private theorem app_eq_zero_of_mem_ker_sections {Z X : Scheme.{0}} (f : Z ⟶ X)
    [IsClosedImmersion f] (U : X.Opens) (s : Γ(X, U)) :
    s ∈ f.ker.sections U ↔ (f.app U).hom s = 0 := by
  have key : ∀ g : Z ⟶ X, g = f.toImage ≫ f.ker.subschemeι →
      ((g.app U).hom s = 0 ↔ (f.ker.subschemeι.app U).hom s = 0) := by
    intro g hg
    subst hg
    have hinj : Function.Injective (f.toImage.app (f.ker.subschemeι ⁻¹ᵁ U)).hom :=
      (ConcreteCategory.bijective_of_isIso (f.toImage.app (f.ker.subschemeι ⁻¹ᵁ U))).injective
    rw [Scheme.Hom.comp_app]
    exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h =>
      (congrArg (f.toImage.app (f.ker.subschemeι ⁻¹ᵁ U)).hom h).trans (map_zero _)⟩
  rw [Scheme.IdealSheafData.mem_sections_iff]
  exact (key f f.toImage_imageι.symm).symm

/-- The class of the chart time coordinate: if `u` corresponds on the open chart to the class of
`t`, then on the ambient space `u` is the class of the ideal section with function `r`. -/
theorem timeClass_of_chart {S0 P P0 : Scheme.{0}} {zero : S0 ⟶ P} {z0 : S0 ⟶ P0} {a0 : P0 ⟶ P}
    [IsClosedImmersion zero] [IsClosedImmersion z0] [IsOpenImmersion a0]
    (hz0 : z0 ≫ a0 = zero) (t : Γ(P0, ⊤)) (hm : t ∈ z0.ker.sections ⊤)
    (u0 : 𝟙_ S0.Modules ⟶ z0.conormal.obj)
    (hu0 : Scheme.Modules.Hom.app u0 ⊤ (1 : Γ(S0, ⊤)) =
      Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
        (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm)))
    (u : 𝟙_ S0.Modules ⟶ zero.conormal.obj)
    (hu : u ≫ (Scheme.Modules.pullbackId S0).inv.app _ ≫
      Stack.conormalSquareMap (i := zero) (i' := z0) (q := a0) (h := 𝟙 S0)
        (hz0.trans (Category.id_comp _).symm) = u0)
    (U0 : P.Opens) (r : Γ(P, U0)) (hU : ⊤ ≤ a0 ⁻¹ᵁ U0) (hr : (a0.appLE U0 ⊤ hU).hom r = t) :
    ∃ (g : Γ(zero.ker.sheaf, U0)) (hz : ⊤ ≤ zero ⁻¹ᵁ U0),
      (zero.ker.sheafι.val.app (Opposite.op U0)).hom g = r ∧
      Scheme.Modules.Hom.app u ⊤ (1 : Γ(S0, ⊤)) =
        Scheme.Modules.Hom.app zero.conormalObjIsoPullbackKer.inv ⊤
          (zero.pullbackSectionsLE zero.ker.sheaf U0 ⊤ hz g) := by
  have hz : ⊤ ≤ zero ⁻¹ᵁ U0 := by
    rw [← hz0]
    exact fun x _ => hU (x := z0 x) trivial
  have ht : (z0.app ⊤).hom t = 0 := (app_eq_zero_of_mem_ker_sections z0 ⊤ t).1 hm
  have hr0 : r ∈ zero.ker.sections U0 := by
    rw [app_eq_zero_of_mem_ker_sections]
    have hcomp : z0.appLE ⊤ ⊤ le_top ≫ 𝟙 _ = z0.appTop := by
      rw [Category.comp_id, Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app]
      rfl
    have h1 : (zero.appLE U0 ⊤ hz).hom r = 0 := by
      have h2 := Scheme.Hom.appLE_comp_appLE z0 a0 U0 ⊤ ⊤ hU le_top
      have h3 : ∀ (g : S0 ⟶ P) (hg : z0 ≫ a0 = g) (hg' : ⊤ ≤ g ⁻¹ᵁ U0)
          (hg'' : ⊤ ≤ (z0 ≫ a0) ⁻¹ᵁ U0), (z0 ≫ a0).appLE U0 ⊤ hg'' = g.appLE U0 ⊤ hg' := by
        intro g hg hg' hg''
        subst hg
        rfl
      rw [← h3 zero hz0 hz (by rw [hz0]; exact hz), ← h2]
      change (z0.appLE ⊤ ⊤ le_top).hom ((a0.appLE U0 ⊤ hU).hom r) = 0
      rw [hr]
      exact (congrArg (fun φ => φ.hom t) (hcomp ▸ (Category.comp_id _).symm)).trans ht
    have h4 := congrArg (zero.appLE U0 ⊤ hz ≫
      S0.presheaf.map (homOfLE (le_top : zero ⁻¹ᵁ U0 ≤ ⊤)).op).hom (rfl : r = r)
    rw [Scheme.Hom.appLE_map] at h4
    rw [← Scheme.Hom.appLE_eq_app, ← Scheme.Hom.appLE_map zero hz
      (homOfLE (le_top : zero ⁻¹ᵁ U0 ≤ ⊤)).op]
    exact (congrArg (S0.presheaf.map (homOfLE (le_top : zero ⁻¹ᵁ U0 ≤ ⊤)).op).hom h1).trans
      (map_zero _)
  let g : Γ(zero.ker.sheaf, U0) := zero.ker.sectionMk r hr0
  have hg : (zero.ker.sheafι.val.app (Opposite.op U0)).hom g = r :=
    Scheme.IdealSheafData.sheafι_app_sectionMk _ _ _
  refine ⟨g, hz, hg, ?_⟩
  -- the section formula for the chart square
  have hsec := conormalSquareMap_app_pullbackSectionsLE (i := zero) (i' := z0) (q := a0)
    (h := 𝟙 S0) (hz0.trans (Category.id_comp _).symm) U0 ⊤ hU g (z0.ker.sectionMk t hm)
    (by
      refine (Scheme.IdealSheafData.sheafι_app_sectionMk _ _ _).trans ?_
      rw [hg, hr]) ⊤ (by exact hz) le_top
  have sq : IsPullback z0 (𝟙 S0) a0 zero :=
    IsPullback.of_vert_isIso_mono ⟨hz0.trans (Category.id_comp _).symm⟩
  have := conormalSquareFlatIso sq
  set x := Scheme.Modules.Hom.app zero.conormalObjIsoPullbackKer.inv (zero ⁻¹ᵁ U0)
    (zero.pullbackSections zero.ker.sheaf U0 g) with hx
  have hy : Scheme.Modules.Hom.app zero.conormalObjIsoPullbackKer.inv ⊤
      (zero.pullbackSectionsLE zero.ker.sheaf U0 ⊤ hz g) =
      (Scheme.Modules.presheaf zero.conormal.obj).map (homOfLE hz).op x :=
    (congrArg (Scheme.Modules.Hom.app zero.conormalObjIsoPullbackKer.inv ⊤)
      (Scheme.Hom.pullbackSectionsLE_apply zero zero.ker.sheaf U0 ⊤ hz g)).trans
      (PresheafOfModules.naturality_apply
        (SheafOfModules.Hom.val zero.conormalObjIsoPullbackKer.inv) (homOfLE hz).op _)
  rw [hy]
  set y := (Scheme.Modules.presheaf zero.conormal.obj).map (homOfLE hz).op x with hydef
  have hid : (𝟙 S0 : S0 ⟶ S0).pullbackSectionsLE zero.conormal.obj (zero ⁻¹ᵁ U0) ⊤
      (by exact hz) x =
      Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId S0).inv.app zero.conormal.obj) ⊤ y := by
    have h1 : (𝟙 S0 : S0 ⟶ S0).pullbackSectionsLE zero.conormal.obj (zero ⁻¹ᵁ U0) ⊤
        (by exact hz) x =
        (𝟙 S0 : S0 ⟶ S0).pullbackSectionsLE zero.conormal.obj ⊤ ⊤ le_rfl y :=
      (Scheme.Hom.pullbackSectionsLE_map (𝟙 S0) zero.conormal.obj (zero ⁻¹ᵁ U0) ⊤ (by exact hz)
        (homOfLE hz) le_rfl x).symm
    have h2 : (𝟙 S0 : S0 ⟶ S0).pullbackSectionsLE zero.conormal.obj ⊤ ⊤ le_rfl y =
        (𝟙 S0 : S0 ⟶ S0).pullbackSections zero.conormal.obj ⊤ y := by
      exact (Scheme.Hom.pullbackSectionsLE_apply (𝟙 S0) zero.conormal.obj ⊤ ⊤ le_rfl y).trans
        (congrArg (fun φ => φ ((𝟙 S0 : S0 ⟶ S0).pullbackSections zero.conormal.obj ⊤ y))
          ((Scheme.Modules.presheaf ((Scheme.Modules.pullback (𝟙 S0)).obj
            zero.conormal.obj)).map_id _))
    have h3 := congrArg (fun z => Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackId S0).inv.app zero.conormal.obj) ⊤ z)
      (Scheme.Hom.pullbackSections_id zero.conormal.obj ⊤ y)
    have h4 := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤
      ((𝟙 S0 : S0 ⟶ S0).pullbackSections zero.conormal.obj ⊤ y))
      ((Scheme.Modules.pullbackId S0).hom_inv_id_app zero.conormal.obj)
    exact h1.trans (h2.trans (h4.symm.trans h3))
  have hu1 := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ (1 : Γ(S0, ⊤))) hu
  have key := hu1.trans (hu0.trans (hsec.symm.trans (congrArg
    (Scheme.Modules.Hom.app (Stack.conormalSquareMap (i := zero) (i' := z0) (q := a0) (h := 𝟙 S0)
      (hz0.trans (Category.id_comp _).symm)) ⊤) hid)))
  have cancel : ∀ {M N : S0.Modules} (φ : M ⟶ N) [IsIso φ] (a b : Γ(M, ⊤)),
      Scheme.Modules.Hom.app φ ⊤ a = Scheme.Modules.Hom.app φ ⊤ b → a = b := by
    intro M N φ _ a b h
    have h' := congrArg (Scheme.Modules.Hom.app (inv φ) ⊤) h
    have hid' : ∀ c : Γ(M, ⊤),
        Scheme.Modules.Hom.app (inv φ) ⊤ (Scheme.Modules.Hom.app φ ⊤ c) = c := fun c =>
      congrArg (fun ψ => Scheme.Modules.Hom.app ψ ⊤ c) (IsIso.hom_inv_id φ)
    rwa [hid', hid'] at h'
  have : IsIso ((Scheme.Modules.pullbackId S0).inv.app zero.conormal.obj) :=
    inferInstanceAs (IsIso ((Scheme.Modules.pullbackId S0).symm.app zero.conormal.obj).hom)
  exact cancel ((Scheme.Modules.pullbackId S0).inv.app zero.conormal.obj) _ _
    (cancel (Stack.conormalSquareMap (i := zero) (i' := z0) (q := a0) (h := 𝟙 S0)
      (hz0.trans (Category.id_comp _).symm)) _ _ key)

end HodgeAtoms
