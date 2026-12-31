module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.normalization_sheaf
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.VanishingFromSectionsFormula
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import StacksFrontier.CategoryTheory.Preadditive.Injective.Adjunction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit

public section
open CategoryTheory CategoryTheory.Limits Opposite
namespace HodgeAtoms
universe r t v u

/-- Let `a`, `b` and `c` be maps of sheaves of modules from `A` to `L`, `N` and `Z` that are surjective
on the objects of a covering class, such that there the kernels of `a` and `b` meet in zero and add up
to the kernel of `c`. Then `A` is the fibre product of `L` and `N` over `Z`, and both maps to `Z` are
epimorphisms. -/
theorem exists_glue_of_charts {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{r}} [HasSheafify J AddCommGrpCat.{t}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
    [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{t})]
    {A L N Z : SheafOfModules.{t} R} (a : A ⟶ L) (b : A ⟶ N) (c : A ⟶ Z) (B : C → Prop)
    (hB : ∀ (U : C) (S : Sieve U), (∀ ⦃V : C⦄ (f : V ⟶ U), B V → S f) → S ∈ J U)
    (ha : ∀ V, B V → Function.Surjective (a.val.app (op V)))
    (hb : ∀ V, B V → Function.Surjective (b.val.app (op V)))
    (hc : ∀ V, B V → Function.Surjective (c.val.app (op V)))
    (h0 : ∀ V, B V → ∀ x, a.val.app (op V) x = 0 → b.val.app (op V) x = 0 → x = 0)
    (h1 : ∀ V, B V → ∀ x, c.val.app (op V) x = 0 →
      ∃ y z, x = y + z ∧ a.val.app (op V) y = 0 ∧ b.val.app (op V) z = 0)
    (h2 : ∀ V, B V → ∀ x, a.val.app (op V) x = 0 → c.val.app (op V) x = 0)
    (h3 : ∀ V, B V → ∀ x, b.val.app (op V) x = 0 → c.val.app (op V) x = 0) :
    ∃ (f : L ⟶ Z) (g : N ⟶ Z), a ≫ f = c ∧ b ≫ g = c ∧ IsPullback a b f g ∧ Epi f ∧ Epi g := by
  haveI : Epi a := Stacks.SheafOfModules.epi_of_surjective_on_covering_objects B hB a ha
  haveI : Epi b := Stacks.SheafOfModules.epi_of_surjective_on_covering_objects B hB b hb
  haveI : Epi c := Stacks.SheafOfModules.epi_of_surjective_on_covering_objects B hB c hc
  -- Kernel inclusions on the covering class extend to all objects, by separatedness.
  have key : ∀ {M₁ : SheafOfModules.{t} R} (φ : A ⟶ M₁) (ψ : A ⟶ Z),
      (∀ V, B V → ∀ x, φ.val.app (op V) x = 0 → ψ.val.app (op V) x = 0) →
      ∀ (U : C) (x : A.val.obj (op U)), φ.val.app (op U) x = 0 → ψ.val.app (op U) x = 0 := by
    intro M₁ φ ψ hφ U x hx
    let T : Sieve U := ⟨fun V f => Z.val.map f.op (ψ.val.app (op U) x) = 0,
      fun {V W f} hf g => by
        show Z.val.map (g ≫ f).op (ψ.val.app (op U) x) = 0
        rw [op_comp, Z.val.map_comp, ModuleCat.comp_apply]
        change Z.val.map g.op (Z.val.map f.op (ψ.val.app (op U) x)) = 0
        rw [show Z.val.map f.op (ψ.val.app (op U) x) = 0 from hf]
        exact (Z.val.map g.op).hom.map_zero⟩
    have hT : T ∈ J U := hB U T fun V f hV => by
      have hφV : φ.val.app (op V) (A.val.map f.op x) = 0 := by
        have h := PresheafOfModules.naturality_apply φ.val f.op x
        rw [hx] at h
        rw [h]
        exact (M₁.val.map f.op).hom.map_zero
      have hcV := hφ V hV (A.val.map f.op x) hφV
      have h := PresheafOfModules.naturality_apply ψ.val f.op x
      rw [hcV] at h
      exact h.symm
    exact Stacks.SheafOfModules.eq_zero_of_locally_eq_zero (ψ.val.app (op U) x) hT
      (fun _ g hg => hg)
  have hker_a := key a c h2
  have hker_b := key b c h3
  have hιa : kernel.ι a ≫ c = 0 := by
    ext U x
    have h1 : a.val.app U ((kernel.ι a).val.app U x) = 0 := by
      change ((kernel.ι a ≫ a).val.app U) x = 0
      rw [kernel.condition]
      rfl
    have h2' := hker_a U.unop ((kernel.ι a).val.app U x) h1
    show c.val.app U ((kernel.ι a).val.app U x) = 0
    exact h2'
  have hιb : kernel.ι b ≫ c = 0 := by
    ext U x
    have h1 : b.val.app U ((kernel.ι b).val.app U x) = 0 := by
      change ((kernel.ι b ≫ b).val.app U) x = 0
      rw [kernel.condition]
      rfl
    have h2' := hker_b U.unop ((kernel.ι b).val.app U x) h1
    show c.val.app U ((kernel.ι b).val.app U x) = 0
    exact h2'
  -- In an abelian category an epimorphism is the cokernel of its kernel, so `c` factors.
  obtain ⟨hcol_a⟩ := Stacks.nonempty_epi_isColimit_cokernel_kernel a
  obtain ⟨hcol_b⟩ := Stacks.nonempty_epi_isColimit_cokernel_kernel b
  let f : L ⟶ Z := hcol_a.desc (CokernelCofork.ofπ c hιa)
  let g : N ⟶ Z := hcol_b.desc (CokernelCofork.ofπ c hιb)
  have hf : a ≫ f = c := hcol_a.fac (CokernelCofork.ofπ c hιa) WalkingParallelPair.one
  have hg : b ≫ g = c := hcol_b.fac (CokernelCofork.ofπ c hιb) WalkingParallelPair.one
  have hEpi_f : Epi f := by
    constructor
    intro W u₁ u₂ heq
    apply (cancel_epi c).mp
    rw [← hf]
    simp only [Category.assoc, heq]
  have hEpi_g : Epi g := by
    constructor
    intro W u₁ u₂ heq
    apply (cancel_epi c).mp
    rw [← hg]
    simp only [Category.assoc, heq]
  -- The comparison map to the pullback.
  have hw : a ≫ f = b ≫ g := hf.trans hg.symm
  let φ : A ⟶ pullback f g := pullback.lift a b hw
  have hφ1 : φ ≫ pullback.fst f g = a := pullback.lift_fst a b hw
  have hφ2 : φ ≫ pullback.snd f g = b := pullback.lift_snd a b hw
  -- Sections of the pullback are determined by their two components.
  have hext : ∀ (V : C) (s t : (pullback f g).val.obj (op V)),
      (pullback.fst f g).val.app (op V) s = (pullback.fst f g).val.app (op V) t →
      (pullback.snd f g).val.app (op V) s = (pullback.snd f g).val.app (op V) t → s = t := by
    intro V s t h1 h2
    let F : SheafOfModules.{t} R ⥤ AddCommGrpCat.{t} :=
      SheafOfModules.toSheaf R ⋙ sheafToPresheaf J AddCommGrpCat.{t} ⋙
        (CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat.{t}).obj (op V)
    have hPB : IsPullback (F.map (pullback.fst f g)) (F.map (pullback.snd f g))
        (F.map f) (F.map g) :=
      (IsPullback.of_hasPullback f g).map F
    let φs : AddCommGrpCat.of (ULift.{t} ℤ) ⟶ F.obj (pullback f g) :=
      AddCommGrpCat.ofHom ⟨⟨fun n : ULift.{t} ℤ => n.down • s, by simp⟩, by
        intro x y
        obtain ⟨x⟩ := x
        obtain ⟨y⟩ := y
        simp [add_zsmul]⟩
    let φt : AddCommGrpCat.of (ULift.{t} ℤ) ⟶ F.obj (pullback f g) :=
      AddCommGrpCat.ofHom ⟨⟨fun n : ULift.{t} ℤ => n.down • t, by simp⟩, by
        intro x y
        obtain ⟨x⟩ := x
        obtain ⟨y⟩ := y
        simp [add_zsmul]⟩
    have hfst : φs ≫ F.map (pullback.fst f g) = φt ≫ F.map (pullback.fst f g) := by
      ext ⟨n⟩
      show (F.map (pullback.fst f g)).hom (n • s) = (F.map (pullback.fst f g)).hom (n • t)
      calc (F.map (pullback.fst f g)).hom (n • s)
          = n • (F.map (pullback.fst f g)).hom s := map_zsmul _ _ _
        _ = n • (F.map (pullback.fst f g)).hom t := by
            rw [show (F.map (pullback.fst f g)).hom s =
              (F.map (pullback.fst f g)).hom t from h1]
        _ = (F.map (pullback.fst f g)).hom (n • t) := (map_zsmul _ _ _).symm
    have hsnd : φs ≫ F.map (pullback.snd f g) = φt ≫ F.map (pullback.snd f g) := by
      ext ⟨n⟩
      show (F.map (pullback.snd f g)).hom (n • s) = (F.map (pullback.snd f g)).hom (n • t)
      calc (F.map (pullback.snd f g)).hom (n • s)
          = n • (F.map (pullback.snd f g)).hom s := map_zsmul _ _ _
        _ = n • (F.map (pullback.snd f g)).hom t := by
            rw [show (F.map (pullback.snd f g)).hom s =
              (F.map (pullback.snd f g)).hom t from h2]
        _ = (F.map (pullback.snd f g)).hom (n • t) := (map_zsmul _ _ _).symm
    have hφ : φs = φt := hPB.hom_ext hfst hsnd
    have hfin := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hφ) ⟨1⟩
    change (1 : ℤ) • s = (1 : ℤ) • t at hfin
    simpa using hfin
  -- The comparison map is a monomorphism by `h0` on the covering class.
  have hMono_φ : Mono φ := by
    apply Stacks.SheafOfModules.mono_of_injective_on_covering_objects B hB φ
    intro V hV x y hxy
    have ea : ∀ z, (pullback.fst f g).val.app (op V) (φ.val.app (op V) z) =
        a.val.app (op V) z := by
      intro z
      have hh := congrArg (fun ψ : A ⟶ L => ψ.val.app (op V) z) hφ1
      simpa using hh
    have eb : ∀ z, (pullback.snd f g).val.app (op V) (φ.val.app (op V) z) =
        b.val.app (op V) z := by
      intro z
      have hh := congrArg (fun ψ : A ⟶ N => ψ.val.app (op V) z) hφ2
      simpa using hh
    have hax : a.val.app (op V) x = a.val.app (op V) y := by
      have h' := congrArg ((pullback.fst f g).val.app (op V)) hxy
      rwa [ea x, ea y] at h'
    have hbx : b.val.app (op V) x = b.val.app (op V) y := by
      have h' := congrArg ((pullback.snd f g).val.app (op V)) hxy
      rwa [eb x, eb y] at h'
    have hsuba : a.val.app (op V) (x - y) = 0 := by rw [map_sub, hax, sub_self]
    have hsubb : b.val.app (op V) (x - y) = 0 := by rw [map_sub, hbx, sub_self]
    exact sub_eq_zero.mp (h0 V hV (x - y) hsuba hsubb)
  -- The comparison map is an epimorphism by `h1` on the covering class.
  have hEpi_φ : Epi φ := by
    apply Stacks.SheafOfModules.epi_of_surjective_on_covering_objects B hB φ
    intro V hV s
    obtain ⟨y0, hy0⟩ := ha V hV ((pullback.fst f g).val.app (op V) s)
    obtain ⟨x0, hx0⟩ := hb V hV ((pullback.snd f g).val.app (op V) s)
    have hfg : f.val.app (op V) ((pullback.fst f g).val.app (op V) s) =
        g.val.app (op V) ((pullback.snd f g).val.app (op V) s) := by
      have hh := congrArg (fun ψ : pullback f g ⟶ Z => ψ.val.app (op V) s) pullback.condition
      simpa using hh
    have e1 : c.val.app (op V) y0 =
        f.val.app (op V) ((pullback.fst f g).val.app (op V) s) := by
      have hh := congrArg (fun ψ : A ⟶ Z => ψ.val.app (op V) y0) hf
      have hh' : f.val.app (op V) (a.val.app (op V) y0) = c.val.app (op V) y0 := by
        simpa using hh
      rw [hy0] at hh'
      exact hh'.symm
    have e2 : c.val.app (op V) x0 =
        g.val.app (op V) ((pullback.snd f g).val.app (op V) s) := by
      have hh := congrArg (fun ψ : A ⟶ Z => ψ.val.app (op V) x0) hg
      have hh' : g.val.app (op V) (b.val.app (op V) x0) = c.val.app (op V) x0 := by
        simpa using hh
      rw [hx0] at hh'
      exact hh'.symm
    have hcc : c.val.app (op V) (y0 - x0) = 0 := by
      rw [map_sub, e1, e2, hfg, sub_self]
    obtain ⟨y1, z1, hsum, hya, hzb⟩ := h1 V hV (y0 - x0) hcc
    refine ⟨y0 - y1, ?_⟩
    apply hext
    · have ea : (pullback.fst f g).val.app (op V) (φ.val.app (op V) (y0 - y1)) =
          a.val.app (op V) (y0 - y1) := by
        have hh := congrArg (fun ψ : A ⟶ L => ψ.val.app (op V) (y0 - y1)) hφ1
        simpa using hh
      rw [ea, map_sub, hy0, hya, sub_zero]
    · have eb : (pullback.snd f g).val.app (op V) (φ.val.app (op V) (y0 - y1)) =
          b.val.app (op V) (y0 - y1) := by
        have hh := congrArg (fun ψ : A ⟶ N => ψ.val.app (op V) (y0 - y1)) hφ2
        simpa using hh
      have hdecomp : y0 - y1 = x0 + z1 := by
        have hh : y0 = (y0 - x0) + x0 := by abel
        rw [hsum] at hh
        rw [hh]
        abel
      rw [eb, hdecomp, map_add, hx0, hzb, add_zero]
  haveI : Mono φ := hMono_φ
  haveI : Epi φ := hEpi_φ
  haveI : IsIso φ := isIso_of_mono_of_epi φ
  have hPB : IsPullback a b f g :=
    (IsPullback.of_hasPullback f g).of_iso' (asIso φ) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using hφ1) (by simpa using hφ2) (by simp) (by simp)
  exact ⟨f, g, hf, hg, hPB, hEpi_f, hEpi_g⟩

end HodgeAtoms
