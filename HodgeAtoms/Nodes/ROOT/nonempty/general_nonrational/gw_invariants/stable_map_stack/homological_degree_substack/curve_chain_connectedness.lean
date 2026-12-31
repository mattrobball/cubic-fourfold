module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_integral_bridges
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_two_point_integral_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover
import Mathlib.RingTheory.RegularLocalRing.Defs

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

namespace HodgeAtoms.ConnectedCurveChain

/-- A finite nonempty chain of smooth integral curves over `ℂ`; `curve` is one link and `trans`
concatenates two such chains, so every chain has positive length. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.finite_nonempty_chain"]
inductive CurveChain (T : Over (Spec (CommRingCat.of ℂ))) : T.left → T.left → Prop where
  | curve (B : Over (Spec (CommRingCat.of ℂ)))
      (locallyFiniteType : LocallyOfFiniteType B.hom)
      (quasiCompact : QuasiCompact B.hom)
      (integral : IsIntegral B.left)
      (smooth : SmoothOfRelativeDimension 1 B.hom)
      (map : B ⟶ T)
      (first last : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ B) :
      CurveChain T (map.left (first.left (⊥ : PrimeSpectrum ℂ)))
        (map.left (last.left (⊥ : PrimeSpectrum ℂ)))
  | trans {x y z : T.left} : CurveChain T x y → CurveChain T y z → CurveChain T x z

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component"]
theorem curveChain_of_connectedComponent
    (T : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    (x y : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T)
    (hxy : connectedComponent (x.left (⊥ : PrimeSpectrum ℂ)) =
      connectedComponent (y.left (⊥ : PrimeSpectrum ℂ))) :
    CurveChain T (x.left (⊥ : PrimeSpectrum ℂ)) (y.left (⊥ : PrimeSpectrum ℂ)) := by
  -- Any ℂ-point is joined to itself by the constant affine-line link.
  have constantLink : ∀ s : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T,
      CurveChain T (s.left (⊥ : PrimeSpectrum ℂ)) (s.left (⊥ : PrimeSpectrum ℂ)) := by
    intro s
    -- The affine line over `Spec ℂ` with the constant map to `T` and its origin point.
    let B : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (𝔸(ULift (Fin 1); Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))
    -- The four curve hypotheses, whose instance resolution needs the un-folded `B`.
    have hL : LocallyOfFiniteType
        ((𝔸(ULift (Fin 1); Spec (CommRingCat.of ℂ))) ↘ Spec (CommRingCat.of ℂ)) := inferInstance
    have hQ : QuasiCompact
        ((𝔸(ULift (Fin 1); Spec (CommRingCat.of ℂ))) ↘ Spec (CommRingCat.of ℂ)) := inferInstance
    have hI : IsIntegral (𝔸(ULift (Fin 1); Spec (CommRingCat.of ℂ))) := inferInstance
    have hS : SmoothOfRelativeDimension 1
        ((𝔸(ULift (Fin 1); Spec (CommRingCat.of ℂ))) ↘ Spec (CommRingCat.of ℂ)) := inferInstance
    let map : B ⟶ T := Over.homMk B.hom (by simp) ≫ s
    let pts : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ B :=
      Over.homMk (AffineSpace.homOfVector (𝟙 _) (fun _ => 0))
        (AffineSpace.homOfVector_over (𝟙 _) (fun _ => 0))
    have hkey : pts ≫ map = s := by
      apply Over.OverMorphism.ext
      have hl : pts.left ≫ map.left = s.left := by
        show AffineSpace.homOfVector (𝟙 _) (fun _ => 0) ≫
            ((𝔸(ULift (Fin 1); Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) ≫ s.left) =
            s.left
        rw [← Category.assoc, AffineSpace.homOfVector_over]
        simp
      exact hl
    have ep : map.left (pts.left (⊥ : PrimeSpectrum ℂ)) =
        s.left (⊥ : PrimeSpectrum ℂ) :=
      congrArg (fun (f : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T) =>
        f.left (⊥ : PrimeSpectrum ℂ)) hkey
    have hc := CurveChain.curve B hL hQ hI hS map pts pts
    rwa [ep] at hc
  -- Each affine integral bridge becomes a single smooth-curve link.
  have link : ∀ (U : Over (Spec (CommRingCat.of ℂ)))
      (_ : IsAffine U.left) (_ : IsIntegral U.left)
      (_ : LocallyOfFiniteType U.hom) (_ : QuasiCompact U.hom)
      (j : U ⟶ T) (a b : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ U),
      CurveChain T ((a ≫ j).left (⊥ : PrimeSpectrum ℂ))
        ((b ≫ j).left (⊥ : PrimeSpectrum ℂ)) := by
    intro U hUa hUi hUl hUq j a b
    by_cases h : a.left (⊥ : PrimeSpectrum ℂ) = b.left (⊥ : PrimeSpectrum ℂ)
    · have hpt : (a ≫ j).left (⊥ : PrimeSpectrum ℂ) =
          (b ≫ j).left (⊥ : PrimeSpectrum ℂ) :=
        congrArg (fun (p : U.left) => j.left p) h
      rw [← hpt]
      exact constantLink (a ≫ j)
    · obtain ⟨D, hDa, hDi, hDl, hDq, hDdim, i, _hi, d_a, d_b, ha, hb⟩ :=
        affineTwoPointIntegralCurve U hUa hUi hUl hUq a b h
      obtain ⟨B, _hBa, hBi, hBl, hBq, hBs, ν, _hνf, _hνs, p, q, hp, hq⟩ :=
        smoothPointedCurveCover D hDa hDi hDl hDq hDdim d_a d_b
      have hpp : p ≫ ν ≫ i ≫ j = a ≫ j := by simp only [← Category.assoc, hp, ha]
      have hqq : q ≫ ν ≫ i ≫ j = b ≫ j := by simp only [← Category.assoc, hq, hb]
      have e1 : (ν ≫ i ≫ j).left (p.left (⊥ : PrimeSpectrum ℂ)) =
          (a ≫ j).left (⊥ : PrimeSpectrum ℂ) :=
        congrArg (fun (f : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T) =>
          f.left (⊥ : PrimeSpectrum ℂ)) hpp
      have e2 : (ν ≫ i ≫ j).left (q.left (⊥ : PrimeSpectrum ℂ)) =
          (b ≫ j).left (⊥ : PrimeSpectrum ℂ) :=
        congrArg (fun (f : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T) =>
          f.left (⊥ : PrimeSpectrum ℂ)) hqq
      have hc := CurveChain.curve B hBl hBq hBi hBs (ν ≫ i ≫ j) p q
      rwa [e1, e2] at hc
  -- Compose the links along the finite bridge sequence.
  obtain ⟨n, -, t, ht0, hty, hbridge⟩ := affineIntegralBridges T x y hxy
  have hcompose : ∀ (m : ℕ)
      (t : Fin (m + 1) → (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T)),
      (∀ i : Fin m, CurveChain T ((t (Fin.castSucc i)).left (⊥ : PrimeSpectrum ℂ))
          ((t (Fin.succ i)).left (⊥ : PrimeSpectrum ℂ))) →
      CurveChain T ((t 0).left (⊥ : PrimeSpectrum ℂ))
        ((t (Fin.last m)).left (⊥ : PrimeSpectrum ℂ)) := by
    intro m
    induction m with
    | zero =>
        intro t _
        exact constantLink (t 0)
    | succ m ih =>
        intro t h
        have hhead := h 0
        have e0 : Fin.castSucc (0 : Fin (m + 1)) = (0 : Fin (m + 2)) := Fin.ext (by simp)
        rw [e0] at hhead
        have htail : ∀ i : Fin m,
            CurveChain T ((t (Fin.succ (Fin.castSucc i))).left (⊥ : PrimeSpectrum ℂ))
              ((t (Fin.succ (Fin.succ i))).left (⊥ : PrimeSpectrum ℂ)) := by
          intro i
          have hi := h (Fin.succ i)
          have e : Fin.castSucc (Fin.succ i) = Fin.succ (Fin.castSucc i) := Fin.ext (by simp)
          rwa [e] at hi
        have hchain := ih (fun j => t (Fin.succ j)) htail
        have elast : Fin.succ (Fin.last m) = Fin.last (m + 1) := Fin.ext (by simp)
        rw [elast] at hchain
        exact CurveChain.trans hhead hchain
  have hchain := hcompose n t (fun i => by
    obtain ⟨U, hUa, hUi, hUl, hUq, j, a, b, ha, hb⟩ := hbridge i
    have hc := link U hUa hUi hUl hUq j a b
    rwa [ha, hb] at hc)
  rw [← ht0, ← hty]
  exact hchain

/-- For a finite-type `ℂ`-scheme, two `ℂ`-points lie in the same connected component exactly when
there is a positive finite sequence of integral finite-type `ℂ`-schemes smooth of relative
dimension one, with `ℂ`-morphisms to the scheme and `ℂ`-points at the ends of each member, whose
first and last images are the given points and whose successive endpoints agree. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness"]
theorem curve_chain_connectedness
    (T : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    (x y : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T) :
    connectedComponent (x.left (⊥ : PrimeSpectrum ℂ)) =
      connectedComponent (y.left (⊥ : PrimeSpectrum ℂ)) ↔
      ∃ (r : ℕ) (B : Fin (r + 1) → Over (Spec (CommRingCat.of ℂ))),
        (∀ i, LocallyOfFiniteType (B i).hom ∧ QuasiCompact (B i).hom ∧
          IsIntegral (B i).left ∧ SmoothOfRelativeDimension 1 (B i).hom) ∧
        ∃ (h : ∀ i, B i ⟶ T)
          (a b : ∀ i, Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ B i),
          a (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) ≫
              h (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = x ∧
          b (Fin.last r) ≫ h (Fin.last r) = y ∧
          ∀ i : Fin r,
            b (Fin.castSucc i) ≫ h (Fin.castSucc i) =
              a (Fin.succ i) ≫ h (Fin.succ i) := by
  -- The two endpoints of a curve chain lie in one connected component.
  have hconn : ∀ {p q : T.left}, CurveChain T p q →
      connectedComponent p = connectedComponent q := by
    intro p q hc
    induction hc with
    | curve B locallyFiniteType quasiCompact integral smooth map first last =>
        have hirr : IrreducibleSpace B.left :=
          ((isIntegral_iff_irreducibleSpace_and_isReduced B.left).mp integral).1
        have hpre : _root_.IsPreconnected (Set.univ : Set B.left) :=
          (@IrreducibleSpace.isIrreducible_univ _ _ hirr).2.isPreconnected
        have himage : _root_.IsPreconnected (map.left '' (Set.univ : Set B.left)) :=
          hpre.image map.left map.left.continuous.continuousOn
        have hstart : map.left (first.left (⊥ : PrimeSpectrum ℂ)) ∈
            map.left '' (Set.univ : Set B.left) :=
          ⟨first.left (⊥ : PrimeSpectrum ℂ), Set.mem_univ _, rfl⟩
        have hfinish : map.left (last.left (⊥ : PrimeSpectrum ℂ)) ∈
            map.left '' (Set.univ : Set B.left) :=
          ⟨last.left (⊥ : PrimeSpectrum ℂ), Set.mem_univ _, rfl⟩
        exact connectedComponent_eq (himage.subset_connectedComponent hstart hfinish)
    | trans _ _ ihxy ihyz => exact ihxy.trans ihyz
  let Explicit := fun
      (x y : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T) =>
    ∃ (r : ℕ) (B : Fin (r + 1) → Over (Spec (CommRingCat.of ℂ))),
      (∀ i, LocallyOfFiniteType (B i).hom ∧ QuasiCompact (B i).hom ∧
        IsIntegral (B i).left ∧ SmoothOfRelativeDimension 1 (B i).hom) ∧
      ∃ (h : ∀ i, B i ⟶ T)
        (a b : ∀ i, Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ B i),
        a (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) ≫
            h (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = x ∧
        b (Fin.last r) ≫ h (Fin.last r) = y ∧
        ∀ i : Fin r,
          b (Fin.castSucc i) ≫ h (Fin.castSucc i) =
            a (Fin.succ i) ≫ h (Fin.succ i)
  have hpoint_ext {A : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType A.hom]
      (u v : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ A)
      (huv : u.left (⊥ : PrimeSpectrum ℂ) = v.left (⊥ : PrimeSpectrum ℂ)) : u = v := by
    apply Over.OverMorphism.ext
    exact AlgebraicGeometry.ext_of_apply_closedPoint_eq A.hom
      (by exact u.w) (by exact v.w) (by
        have hclosed : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) :=
          Subsingleton.elim _ _
        simpa only [hclosed] using huv)
  -- Actual ℂ-points form the endpoints while the existing `CurveChain` stores their underlying
  -- topological points. Integrality gives the connected-component direction below; the bridge
  -- retains equality in the category of ℂ-schemes.
  have hexplicit : ∀ {p q : T.left}
      (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T),
      x.left (⊥ : PrimeSpectrum ℂ) = p → CurveChain T p q →
      ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T,
        y.left (⊥ : PrimeSpectrum ℂ) = q ∧ Explicit x y ∧
          ∀ z, Explicit y z → Explicit x z := by
    intro p q x hx hc
    induction hc generalizing x with
    | curve B₀ locallyFiniteType quasiCompact integral smooth map first last =>
        let y := last ≫ map
        have hstart : first ≫ map = x := by
          apply hpoint_ext
          exact hx.symm
        refine ⟨y, ?_, ?_, ?_⟩
        · change (last ≫ map).left (⊥ : PrimeSpectrum ℂ) = _
          rfl
        · refine ⟨0, fun _ => B₀,
            fun _ => ⟨locallyFiniteType, quasiCompact, integral, smooth⟩,
            fun _ => map, fun _ => first, fun _ => last, ?_, ?_, ?_⟩
          · exact hstart
          · rfl
          · intro i
            exact Fin.elim0 i
        · intro z hz
          rcases hz with ⟨r, B, hB, h, a, b, h0, hlast, hmatch⟩
          refine ⟨r + 1, Fin.cons B₀ B,
            Fin.cons ⟨locallyFiniteType, quasiCompact, integral, smooth⟩ hB,
            Fin.cons map h, Fin.cons first a, Fin.cons last b, ?_, hlast, ?_⟩
          · exact hstart
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · change last ≫ map = a 0 ≫ h 0
              exact h0.symm
            · exact hmatch j
    | trans _ _ ihxy ihyz =>
        obtain ⟨m, hm, chain₁, extend₁⟩ := ihxy x hx
        obtain ⟨z, hz, chain₂, extend₂⟩ := ihyz m hm
        refine ⟨z, hz, extend₁ z chain₂, ?_⟩
        intro w hw
        exact extend₁ w (extend₂ w hw)
  -- The explicit equations imply the point equations required by the unchanged `CurveChain`.
  have hchain : ∀ (r : ℕ) (B : Fin (r + 1) → Over (Spec (CommRingCat.of ℂ)))
      (_ : ∀ i, LocallyOfFiniteType (B i).hom ∧ QuasiCompact (B i).hom ∧
          IsIntegral (B i).left ∧ SmoothOfRelativeDimension 1 (B i).hom)
      (h : ∀ i, B i ⟶ T) (a b : ∀ i, Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ B i)
      (x y : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T),
      a (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) ≫
          h (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = x →
      b (Fin.last r) ≫ h (Fin.last r) = y →
      (∀ i : Fin r,
        b (Fin.castSucc i) ≫ h (Fin.castSucc i) =
          a (Fin.succ i) ≫ h (Fin.succ i)) →
      CurveChain T (x.left (⊥ : PrimeSpectrum ℂ)) (y.left (⊥ : PrimeSpectrum ℂ)) := by
    intro r
    induction r with
    | zero =>
        intro B hB h a b x y hx hy _
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hB ⟨0, Nat.zero_lt_succ 0⟩
        have hxpt : (h ⟨0, Nat.zero_lt_succ 0⟩).left
            ((a ⟨0, Nat.zero_lt_succ 0⟩).left (⊥ : PrimeSpectrum ℂ)) =
            x.left (⊥ : PrimeSpectrum ℂ) := by
          change ((a ⟨0, Nat.zero_lt_succ 0⟩).left ≫
            (h ⟨0, Nat.zero_lt_succ 0⟩).left) (⊥ : PrimeSpectrum ℂ) = _
          exact congrArg (fun f : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T =>
            f.left (⊥ : PrimeSpectrum ℂ)) hx
        have hypt : (h (Fin.last 0)).left
            ((b (Fin.last 0)).left (⊥ : PrimeSpectrum ℂ)) =
            y.left (⊥ : PrimeSpectrum ℂ) := by
          change ((b (Fin.last 0)).left ≫ (h (Fin.last 0)).left)
            (⊥ : PrimeSpectrum ℂ) = _
          exact congrArg (fun f : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T =>
            f.left (⊥ : PrimeSpectrum ℂ)) hy
        rw [← hxpt, ← hypt]
        exact CurveChain.curve _ h₁ h₂ h₃ h₄ _ _ _
    | succ r ih =>
        intro B hB h a b x y hx hy hmatch
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hB ⟨0, Nat.zero_lt_succ (r + 1)⟩
        have hxpt : (h ⟨0, Nat.zero_lt_succ (r + 1)⟩).left
            ((a ⟨0, Nat.zero_lt_succ (r + 1)⟩).left (⊥ : PrimeSpectrum ℂ)) =
            x.left (⊥ : PrimeSpectrum ℂ) := by
          change ((a ⟨0, Nat.zero_lt_succ (r + 1)⟩).left ≫
            (h ⟨0, Nat.zero_lt_succ (r + 1)⟩).left) (⊥ : PrimeSpectrum ℂ) = _
          exact congrArg (fun f : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T =>
            f.left (⊥ : PrimeSpectrum ℂ)) hx
        have hmid : b ⟨0, Nat.zero_lt_succ (r + 1)⟩ ≫
            h ⟨0, Nat.zero_lt_succ (r + 1)⟩ =
            a (Fin.succ ⟨0, Nat.zero_lt_succ r⟩) ≫ h (Fin.succ ⟨0, Nat.zero_lt_succ r⟩) := by
          simpa using hmatch ⟨0, Nat.zero_lt_succ r⟩
        rw [← hxpt]
        refine CurveChain.trans
          (CurveChain.curve _ h₁ h₂ h₃ h₄
            (h ⟨0, Nat.zero_lt_succ (r + 1)⟩)
            (a ⟨0, Nat.zero_lt_succ (r + 1)⟩)
            (b ⟨0, Nat.zero_lt_succ (r + 1)⟩)) ?_
        refine ih (fun i => B i.succ) (fun i => hB i.succ) (fun i => h i.succ)
          (fun i => a i.succ) (fun i => b i.succ)
          (b ⟨0, Nat.zero_lt_succ (r + 1)⟩ ≫ h ⟨0, Nat.zero_lt_succ (r + 1)⟩) y ?_ hy
          (fun i => hmatch i.succ)
        · simpa using hmid.symm
  constructor
  · intro hxy
    rcases hexplicit x rfl (curveChain_of_connectedComponent T x y hxy) with
      ⟨z, hz, hxyz, _⟩
    have hzy : z = y := hpoint_ext z y hz
    subst z
    exact hxyz
  · intro hxy
    change Explicit x y at hxy
    rcases hxy with ⟨r, B, hB, h, a, b, hx, hy, hmatch⟩
    exact hconn (hchain r B hB h a b x y hx hy hmatch)

end HodgeAtoms.ConnectedCurveChain

end
