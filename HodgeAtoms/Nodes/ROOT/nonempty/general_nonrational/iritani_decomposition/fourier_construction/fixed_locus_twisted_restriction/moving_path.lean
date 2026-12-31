module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack
variable {C : Type*} [Category* C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

open HodgeAtoms.BigJAssembly

/-- A chain of triangles with compatible difference operators. The list
records just the selected retracts of the fibres, in order. -/
inductive BigJFixedMovingPath : List C → {X Y : C} → (X ⟶ Y) → (X ⟶ X) → (Y ⟶ Y) → Prop where
  | nil {X Y : C} {a : X ⟶ X} {v : Y ⟶ Y} (e : X ≅ Y) (h : a ≫ e.hom = e.hom ≫ v) :
      BigJFixedMovingPath [] e.hom a v
  | cons {K B D E Z : C} {L : List C} {k : K ⟶ B} {d : B ⟶ D} {j : D ⟶ K⟦(1 : ℤ)⟧}
      {r : D ⟶ E} {w : K ⟶ K} {a : B ⟶ B} {v : D ⟶ D} {t : E ⟶ E}
      (W : Triangle.mk k d j ∈ distTriang C) (N : Retract Z K)
      (hk : w ≫ k = k ≫ a) (hd : a ≫ d = d ≫ v) (hj : v ≫ j = j ≫ w⟦(1 : ℤ)⟧')
      (lp : N.i ≫ w = 0) (lr : w ≫ N.r = 0) (il : IsIso (w + N.r ≫ N.i))
      (tail : BigJFixedMovingPath L r v t) : BigJFixedMovingPath (Z :: L) (d ≫ r) a t

/-- The same chain works after squaring all its difference operators. -/
theorem bigJFixed_path_square {B D : C} {a : B ⟶ B} {v : D ⟶ D} {d : B ⟶ D} {L : List C}
    (h : BigJFixedMovingPath L d a v) : BigJFixedMovingPath L d (a ≫ a) (v ≫ v) := by
  induction h with
  | nil e h => exact .nil e (by rw [Category.assoc,h,← Category.assoc,h,Category.assoc])
  | @cons K B D E Z L k d j r w a v t W N hk hd hj lp lr il tail ih =>
    exact .cons (w := w ≫ w) W N
      (by rw [Category.assoc,hk,← Category.assoc,hk,Category.assoc])
      (by rw [Category.assoc,hd,← Category.assoc,hd,Category.assoc])
      (by rw [Category.assoc,hj,← Category.assoc,hj,Category.assoc,Functor.map_comp])
      (by rw [← Category.assoc,lp,zero_comp]) (by rw [Category.assoc,lr,comp_zero])
      (bigJFixed_separation_square N w lp lr il) ih

/-- Restrict all arrows of a chain to the given separated endpoint
summands without requiring semisimplicity at intermediate objects. -/
theorem bigJFixed_path_restrict {B D X Y : C} {a : B ⟶ B} {v : D ⟶ D} {d : B ⟶ D} {L : List C}
    (h : BigJFixedMovingPath L d a v) (P : Retract X B) (Q : Retract Y D)
    (pp : P.i ≫ a = 0) (pr : a ≫ P.r = 0) (ip : IsIso (a + P.r ≫ P.i))
    (qp : Q.i ≫ v = 0) (qr : v ≫ Q.r = 0) (iq : IsIso (v + Q.r ≫ Q.i)) :
    TrianglePath L (P.i ≫ d ≫ Q.r) := by
  induction L generalizing B D X Y with
  | nil =>
    cases h with
    | nil e he =>
      have h₁ := bigJFixed_projector_compatibility P Q a v pp pr qp qr ip iq e.hom he
      have he' : v ≫ e.inv = e.inv ≫ a := by
        apply (cancel_epi e.hom).mp
        rw [← Category.assoc,← he,Category.assoc,e.hom_inv_id,Category.comp_id,e.hom_inv_id_assoc]
      have h₂ := bigJFixed_projector_compatibility Q P v a qp qr pp pr iq ip e.inv he'
      refine TrianglePath.nil (⟨P.i ≫ e.hom ≫ Q.r, Q.i ≫ e.inv ≫ P.r,?_,?_⟩ : X ≅ Y)
      · simp only [Category.assoc,reassoc_of% h₁,P.retract_assoc,e.hom_inv_id_assoc,P.retract]
      · simp only [Category.assoc,reassoc_of% h₂,Q.retract_assoc,e.inv_hom_id_assoc,Q.retract]
  | cons Z L ih =>
    cases h with
    | @cons K _ D' _ _ _ k d j r w _ v' _ W N hk hd hj lp lr il tail =>
      obtain ⟨T,M,hm,hi,hr,hu,tri⟩ := bigJFixed_moving_cone W N P w a v'
        hk hd hj lp lr il pp pr ip
      have path := ih (bigJFixed_path_square tail) M Q hi hr hu
        (by rw [← Category.assoc,qp,zero_comp]) (by rw [Category.assoc,qr,comp_zero])
        (bigJFixed_separation_square Q v qp qr iq)
      have eq : (P.i ≫ d ≫ M.r) ≫ M.i ≫ r ≫ Q.r = P.i ≫ (d ≫ r) ≫ Q.r := by
        simp only [Category.assoc,reassoc_of% hm,P.retract_assoc]
      rw [← eq]
      exact .cons tri path

/-- Pass the chain of moving relative fibres to the shifted prestable
cotangent terms at the two endpoints. -/
theorem bigJFixed_moving_path {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {A A' B D S T X Y : C}
    {f : A ⟶ B} {b : B ⟶ S} {m : S ⟶ A⟦(1 : ℤ)⟧}
    {g : A' ⟶ D} {c : D ⟶ T} {n : T ⟶ A'⟦(1 : ℤ)⟧}
    {d : B ⟶ D} {L : List C}
    (U : Triangle.mk f b m ∈ distTriang C)
    (V : Triangle.mk g c n ∈ distTriang C)
    (s : S ⟶ T) (h : b ≫ s = d ≫ c)
    (P : Retract X S) (Q : Retract Y T)
    (a : A ⟶ A) (a' : A' ⟶ A') (u : B ⟶ B) (v : D ⟶ D)
    (x : S ⟶ S) (y : T ⟶ T)
    (hf : a ≫ f = f ≫ u) (hb : u ≫ b = b ≫ x) (hm : x ≫ m = m ≫ a⟦(1 : ℤ)⟧')
    (hg : a' ≫ g = g ≫ v) (hc : v ≫ c = c ≫ y) (hn : y ≫ n = n ≫ a'⟦(1 : ℤ)⟧')
    (W : BigJFixedMovingPath L d u v)
    (ia : IsIso a) (ia' : IsIso a')
    (pp : P.i ≫ x = 0) (pr : x ≫ P.r = 0) (ip : IsIso (x + P.r ≫ P.i))
    (qp : Q.i ≫ y = 0) (qr : y ≫ Q.r = 0) (iq : IsIso (y + Q.r ≫ Q.i)) :
    TrianglePath L (P.i ≫ s ≫ Q.r) := by
  obtain ⟨M,hr,hi,h₁,h₂,h₃⟩ := bigJFixed_invariant_source U P a u x hf hb hm ia pp pr ip
  obtain ⟨N,hr',_,h₄,h₅,h₆⟩ := bigJFixed_invariant_source V Q a' v y hg hc hn ia' qp qr iq
  have path := bigJFixed_path_restrict W M N h₁ h₂ h₃ h₄ h₅ h₆
  rw [hr',← Category.assoc d,← h,← Category.assoc M.i,← Category.assoc M.i,hi] at path
  simpa only [Category.assoc] using path

end HodgeAtoms.Stack
