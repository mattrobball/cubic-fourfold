module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.descend_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.descend_on_points
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.square_calculus
public section
open AlgebraicGeometry CategoryTheory MonoidalCategory Scheme.Modules
open Stacks.AlgebraicGeometry
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- Restricting a comparison to a point agrees with comparing at the
composite point. -/
theorem seidelSectionRestriction {X Y Z : Scheme.{0}} (f : X ⟶ Y) (M N : Y.Modules)
    (e : (pullback f).obj M ⟶ (pullback f).obj N)
    (a : Z ⟶ X) (c : Z ⟶ Y) (ha : a ≫ f = c)
    (t : S ⟶ Z) (u : S ⟶ X) (hu : t ≫ a = u) (hx : u ≫ f = t ≫ c)
    (r : (pullback (t ≫ c)).obj M ⟶ (pullback (t ≫ c)).obj N)
    (hr : ((pullbackComp u f ≪≫ pullbackCongr hx).app M).hom ≫ r =
      (pullback u).map e ≫ ((pullbackComp u f ≪≫ pullbackCongr hx).app N).hom) :
    (pullback t).map ((pullModComp a f c ha M).hom ≫
      (modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e ≫
      (pullModComp a f c ha N).inv) ≫ ((pullbackComp t c ≪≫ pullbackCongr rfl).app N).hom =
    ((pullbackComp t c ≪≫ pullbackCongr rfl).app M).hom ≫ r := by
  have ex := Stack.pullbackComp_assoc_of_eq ha hu rfl hx M
  have ey := Stack.pullbackComp_assoc_of_eq ha hu rfl hx N
  let k := pullbackComp t a ≪≫ pullbackCongr hu
  let i := (pullbackComp a f ≪≫ pullbackCongr ha).app M
  let j := (pullbackComp a f ≪≫ pullbackCongr ha).app N
  let m := (pullbackComp t c ≪≫ pullbackCongr rfl).app M
  let n := (pullbackComp t c ≪≫ pullbackCongr rfl).app N
  change (pullback t).map i.hom ≫ m.hom = k.hom.app _ ≫ ((pullbackComp u f ≪≫ pullbackCongr hx).app M).hom at ex
  change (pullback t).map j.hom ≫ n.hom = k.hom.app _ ≫ ((pullbackComp u f ≪≫ pullbackCongr hx).app N).hom at ey
  have hi : i = (pullModComp a f c ha M).symm := (pullModComp_symm_app a f c ha M).symm
  have hj : j = (pullModComp a f c ha N).symm := (pullModComp_symm_app a f c ha N).symm
  rw [← Iso.symm_inv (pullModComp a f c ha M), ← Iso.symm_hom (pullModComp a f c ha N), ← hi, ← hj]
  change (pullback t).map (i.inv ≫ (pullback a).map e ≫ j.hom) ≫ n.hom = m.hom ≫ r
  apply (cancel_epi ((pullback t).map i.hom)).mp
  rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc, Functor.map_comp,
    Category.assoc, ey, ← Category.assoc _ m.hom, ex, Category.assoc, hr]
  exact k.hom.naturality_assoc e _

/-- A map to a line on an fpqc cover descends when its values at points
agree over every geometric fibre and its source is framed by the line. -/
theorem seidelSectionDescent {X Y : Over S} (f : X ⟶ Y)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    [IsReduced (Limits.pullback f.left f.left)]
    [LocallyOfFiniteType (Limits.pullback.fst f.left f.left ≫ X.hom)]
    (M N : Y.left.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left N]
    (e : (pullback f.left).obj M ⟶ (pullback f.left).obj N)
    {J : Type} [Fintype J]
    (i : J → ((pullback f.left).obj N ⟶ (pullback f.left).obj M))
    (r : J → ((pullback f.left).obj M ⟶ (pullback f.left).obj N))
    (hs : ∑ j, r j ≫ i j = 𝟙 _)
    (h : ∀ (u v : 𝟙_ (Over S) ⟶ X) (x : S ⟶ Y.left)
      (hu : u.left ≫ f.left = x) (hv : v.left ≫ f.left = x),
      ∃ l : (pullback x).obj M ⟶ (pullback x).obj N,
      ((pullbackComp u.left f.left ≪≫ pullbackCongr hu).app M).hom ≫ l =
        (pullback u.left).map e ≫ ((pullbackComp u.left f.left ≪≫ pullbackCongr hu).app N).hom ∧
      ((pullbackComp v.left f.left ≪≫ pullbackCongr hv).app M).hom ≫ l =
        (pullback v.left).map e ≫ ((pullbackComp v.left f.left ≪≫ pullbackCongr hv).app N).hom) :
    ∃ m : M ⟶ N, (pullback f.left).map m = e := by
  apply descentHomOfPullbackComparison f.left M N e
  intro a b c ha hb
  let Z : Over S := Over.mk (a ≫ X.hom)
  have : IsReduced Z.left := inferInstanceAs (IsReduced (Limits.pullback f.left f.left))
  have : LocallyOfFiniteType Z.hom := inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst f.left f.left ≫ X.hom))
  let T := pullback a
  let m := (pullbackComp a f.left ≪≫ pullbackCongr ha).app M
  let n := (pullbackComp a f.left ≪≫ pullbackCongr ha).app N
  have he : ∑ j, T.map (r j) ≫ T.map (i j) = 𝟙 _ := by
    simpa only [Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id] using congrArg T.map hs
  apply complexPoints_detect_sums Z ((pullback c).obj N)
    (fun j => n.inv ≫ T.map (i j) ≫ m.hom) (fun j => m.inv ≫ T.map (r j) ≫ n.hom)
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Preadditive.comp_sum]
        simp only [← Category.assoc _ _ m.hom, ← Preadditive.sum_comp, he]
        exact (congrArg (fun k => k ≫ m.hom) (Category.comp_id m.inv)).trans m.inv_hom_id)
    (fun _ : Unit => 𝟙 _) (fun _ => 𝟙 _) (by simp)
  intro t
  let u : 𝟙_ (Over S) ⟶ X := Over.homMk (t.left ≫ a) (by rw [Category.assoc]; exact t.w)
  have hab : b ≫ X.hom = a ≫ X.hom := by
    rw [← f.w, ← Category.assoc, hb, ← Category.assoc, ha]
  let v : 𝟙_ (Over S) ⟶ X := Over.homMk (t.left ≫ b) (by rw [Category.assoc, hab]; exact t.w)
  have hu : u.left ≫ f.left = t.left ≫ c := (Category.assoc _ _ _).trans (by rw [ha])
  have hv : v.left ≫ f.left = t.left ≫ c := (Category.assoc _ _ _).trans (by rw [hb])
  obtain ⟨l, hl, hl'⟩ := h u v _ hu hv
  apply (cancel_mono ((pullbackComp t.left c ≪≫ pullbackCongr rfl).app N).hom).mp
  exact (seidelSectionRestriction f.left M N e a c ha t.left u.left rfl hu l hl).trans
    (seidelSectionRestriction f.left M N e b c hb t.left v.left rfl hv l hl').symm

end HodgeAtoms
